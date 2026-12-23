import Canon.Lemmas.AlgebraicTopology.LoopObject
import Canon.Lemmas.AlgebraicTopology.MooreElements
import Canon.Lemmas.DerivedGeometry.RanContractible.CoefficientForms
import Canon.Lemmas.DerivedGeometry.RanContractible.PointwiseHomology

/-!
# The space of maps from one cell into a complex with coefficients

For a semifree complex `W` over the ground ring and a family `ι` of dg algebras, the cycles of
degree `p` with coefficients in `ι j ⊗ Ω(Δⁿ)` form a simplicial module-valued functor of `j`, the
space of maps from a cell of degree `p`. Over a `ℚ`-algebra its normalised homology in degree `n`
is the homology of `W` with coefficients in `ι j` in degree `n + p`, naturally.

## Main definitions and results

* `DerivedGeometry.RanContractible.coefficientSpace`: the simplicial functor.
* `DerivedGeometry.RanContractible.coefficientSpaceHomologyIso`: its homology.
-/

universe u

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology CategoryTheory.SimplicialObject

noncomputable section

namespace DerivedGeometry.RanContractible

attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

section Homology

variable {V : Type*} [Category* V] [Abelian V] {S : ShortComplex V} {C : ChainComplex V ℕ} {n : ℕ}

/-- A map of a short complex to one degree of a chain complex, zero on the last term. -/
def homToSc' (f₁ : S.X₁ ⟶ C.X (n + 1)) (f₂ : S.X₂ ⟶ C.X n) (h : f₁ ≫ C.d (n + 1) n = S.f ≫ f₂)
    (h' : f₂ ≫ C.d n ((ComplexShape.down ℕ).next n) = 0) :
    S ⟶ C.sc' (n + 1) n ((ComplexShape.down ℕ).next n) where
  τ₁ := f₁
  τ₂ := f₂
  τ₃ := 0
  comm₁₂ := h
  comm₂₃ := h'.trans comp_zero.symm

/-- The homology of a short complex that maps to one degree of a chain complex by an isomorphism on
homology. -/
def homologyIsoOfSc' (t : S ⟶ C.sc' (n + 1) n ((ComplexShape.down ℕ).next n))
    (_ : ShortComplex.QuasiIso t) : S.homology ≅ C.homology n :=
  asIso (ShortComplex.homologyMap t) ≪≫ (ShortComplex.homologyMapIso
    (C.isoSc' (n + 1) n ((ComplexShape.down ℕ).next n) (ChainComplex.prev ℕ n) rfl)).symm

/-- A map of simplicial objects, on the normalised chains. -/
abbrev mooreMap {X Y : SimplicialObject V} (f : X ⟶ Y) : mooreChains X ⟶ mooreChains Y :=
  (normalizedMooreComplex V).map f

end Homology

variable {k : Type u} [CommRing k] {J : Type (u + 1)} [Category.{u} J]

/-- Tensoring with the forms on one simplex, as a functor. -/
def formsFunctor (l : SimplexCategoryᵒᵖ) : CommDGAlgCat.{u} k ⥤ CommDGAlgCat.{u} k where
  obj R := (tensorForms R).obj l
  map f := (tensorFormsHom f).app l
  map_id R := by rw [tensorFormsHom_id]; rfl
  map_comp f g := by rw [tensorFormsHom_comp]; rfl

/-- Restriction along an operator, natural in the algebra. -/
def formsRestrict {l l' : SimplexCategoryᵒᵖ} (θ : l ⟶ l') :
    formsFunctor (k := k) l ⟶ formsFunctor l' where
  app R := (tensorForms R).map θ
  naturality _ _ f := ((tensorFormsHom f).naturality θ).symm

variable (W : SemifreeModule (groundAlgebra k).obj) (ι : J ⥤ CommDGAlgCat.{u} k) (p : ℤ)

/-- The space of maps from a cell of degree `p` into `W` with coefficients in the algebras `ι j`:
the cycles of degree `p` with coefficients in `ι j ⊗ Ω(Δ^•)`. -/
def coefficientSpace : SimplicialObject (J ⥤ ModuleCat.{u} k) where
  obj l := ι ⋙ formsFunctor l ⋙ cycleFunctor W p
  map θ := Functor.whiskerLeft ι (Functor.whiskerRight (formsRestrict θ) (cycleFunctor W p))
  map_id l := NatTrans.ext (funext fun j =>
    (congrArg (cycleFunctor W p).map ((tensorForms (ι.obj j)).map_id l)).trans
      ((cycleFunctor W p).map_id _))
  map_comp θ θ' := NatTrans.ext (funext fun j =>
    (congrArg (cycleFunctor W p).map ((tensorForms (ι.obj j)).map_comp θ θ')).trans
      ((cycleFunctor W p).map_comp _ _))

theorem coefficientSpace_δ_apply {n : ℕ} (i : Fin (n + 2)) (j : J)
    (x : ((coefficientSpace W ι p) _⦋n + 1⦌).obj j) :
    (((coefficientSpace W ι p).δ i).app j x).1 = faceChain (ι.obj j) W i x.1 :=
  rfl

/-- Coefficients and scalars commute. -/
theorem smul_scalar_comm {T : CommDGAlgCat.{u} k} (a : T.obj.carrier) (c : k) (x : Chain W T) :
    a • (c • x) = c • (a • x) :=
  Finsupp.ext fun i => mul_smul_comm c a (x i)

/-- The product with the fundamental form, on cycles. -/
def fundamentalLinear (R : CommDGAlgCat.{u} k) (n : ℕ) :
    chainCycles W R (n + p) →ₗ[k] chainCycles W (formsLevel R n) p where
  toFun z := ⟨fundamentalForm R n • constantChain R W n z.1, by
      have h := smul_mem_chainDeg W (fundamentalForm_mem R n)
        (chainMap_mem W (constants R (op ⦋n⦌)) z.2.1)
      rwa [neg_add_cancel_left] at h,
    chainD_fundamental_smul z.2.2⟩
  map_add' z z' := Subtype.ext
    ((congrArg (fundamentalForm R n • ·) (map_add (constantChain R W n) z.1 z'.1)).trans
      (smul_add _ _ _))
  map_smul' c z := Subtype.ext
    ((congrArg (fundamentalForm R n • ·) (map_smul (constantChain R W n) c z.1)).trans
      (smul_scalar_comm W _ c _))

/-- A chain, capped, as a cycle of the next dimension. -/
def capLinear (R : CommDGAlgCat.{u} k) (n : ℕ) :
    chainDeg W R (n + p + 1) →ₗ[k] chainCycles W (formsLevel R (n + 1)) p where
  toFun w := ⟨((n : ℤ).negOnePow : ℤ) •
      chainD W (formsLevel R (n + 1)) (capForm R n • constantChain R W (n + 1) w.1), by
      have h := smul_mem_chainDeg W (capForm_mem R n)
        (chainMap_mem W (constants R (op ⦋n + 1⦌)) w.2)
      rw [show -(n : ℤ) + (n + p + 1) = p + 1 by ring] at h
      exact zsmul_mem (chainD_mem_cycles W h) _⟩
  map_add' w w' := Subtype.ext (by
    show _ • chainD W _ (_ • constantChain R W (n + 1) (w.1 + w'.1)) = _ • _ + _ • _
    rw [map_add, smul_add, map_add, zsmul_add])
  map_smul' c w := Subtype.ext (by
    show _ • chainD W _ (_ • constantChain R W (n + 1) (c • w.1)) = c • (_ • _)
    rw [map_smul (constantChain R W (n + 1)), smul_scalar_comm, map_smul (chainD W _), smul_comm])

/-- The product with the fundamental form is natural in the algebra. -/
theorem chainMap_fundamentalLinear {R R' : CommDGAlgCat.{u} k} (f : R ⟶ R') (n : ℕ)
    (z : chainCycles W R (n + p)) :
    chainMap W ((tensorFormsHom f).app (op ⦋n⦌)) (fundamentalLinear W p R n z).1 =
      fundamentalForm R' n • constantChain R' W n (chainMap W f z.1) := by
  refine (chainMap_smul W _ (fundamentalForm R n) (constantChain R W n z.1)).trans ?_
  rw [map_fundamentalForm, ← chainMap_comp, ← chainMap_comp, constants_tensorFormsHom]

/-- The capped chains are natural in the algebra. -/
theorem chainMap_capLinear {R R' : CommDGAlgCat.{u} k} (f : R ⟶ R') (n : ℕ)
    (w : chainDeg W R (n + p + 1)) :
    chainMap W ((tensorFormsHom f).app (op ⦋n + 1⦌)) (capLinear W p R n w).1 =
      ((n : ℤ).negOnePow : ℤ) • chainD W (formsLevel R' (n + 1))
        (capForm R' n • constantChain R' W (n + 1) (chainMap W f w.1)) := by
  refine (map_zsmul (chainMap W _) _ _).trans (congrArg _ ?_)
  rw [chainMap_chainD, chainMap_smul, map_capForm, ← chainMap_comp, ← chainMap_comp,
    constants_tensorFormsHom]

/-- The product with the fundamental form, natural in the algebra. -/
def fundamentalProduct (n : ℕ) :
    ι ⋙ cycleFunctor W (n + p) ⟶ (coefficientSpace W ι p) _⦋n⦌ where
  app j := ModuleCat.ofHom (fundamentalLinear W p (ι.obj j) n)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun z => Subtype.ext
    (chainMap_fundamentalLinear W p (ι.map f) n z).symm)

/-- A chain of degree `n + p + 1` as a simplex of dimension `n + 1` with the faces other than the
zeroth zero. -/
def capBoundary (n : ℕ) :
    ι ⋙ chainFunctor W (n + p + 1) ⟶ (coefficientSpace W ι p) _⦋n + 1⦌ where
  app j := ModuleCat.ofHom (capLinear W p (ι.obj j) n)
  naturality _ _ f := ModuleCat.hom_ext (LinearMap.ext fun w => Subtype.ext
    (chainMap_capLinear W p (ι.map f) n w).symm)

variable {W ι p}

/-- The faces of the capped chains. -/
theorem capLinear_face {R : CommDGAlgCat.{u} k} (n : ℕ) (i : Fin (n + 2))
    (w : chainDeg W R (n + p + 1)) :
    faceChain R W i (capLinear W p R n w).1 =
      if i = 0 then fundamentalForm R n • constantChain R W n (chainD W R w.1) else 0 := by
  refine (map_zsmul (faceChain R W i) _ _).trans ?_
  rw [chainMap_chainD, faceChain_capForm_smul]
  split_ifs with h
  · rw [chainD_smul, d_fundamentalForm, ← chainMap_chainD,
      Twist.twist_apply (fundamentalForm_mem R n), zero_smul, zero_add, smul_assoc, smul_smul,
      Int.negOnePow_neg, Int.units_coe_mul_self, one_smul]
  · rw [zero_smul, map_zero, smul_zero]

variable (W ι p)

theorem capBoundary_δ_succ (n : ℕ) (i : Fin (n + 1)) :
    capBoundary W ι p n ≫ (coefficientSpace W ι p).δ i.succ = 0 :=
  NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun w =>
    Subtype.ext ((capLinear_face n i.succ w).trans (if_neg (Fin.succ_ne_zero i)))))

theorem fundamentalProduct_δ (n : ℕ) (i : Fin (n + 2)) :
    fundamentalProduct W ι p (n + 1) ≫ (coefficientSpace W ι p).δ i = 0 :=
  NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun z =>
    Subtype.ext (isFacelessChain_iff.1 (isFacelessChain_fundamental z.1) i)))

theorem fundamentalProduct_factors (n : ℕ) :
    (NormalizedMooreComplex.objX (coefficientSpace W ι p) n).Factors
      (fundamentalProduct W ι p n) := by
  cases n with
  | zero => exact Subobject.top_factors _
  | succ n => exact factors_objX _ _ fun i => fundamentalProduct_δ W ι p n i.succ

theorem capBoundary_factors (n : ℕ) :
    (NormalizedMooreComplex.objX (coefficientSpace W ι p) (n + 1)).Factors (capBoundary W ι p n) :=
  factors_objX _ _ (capBoundary_δ_succ W ι p n)

/-- The boundary of a capped chain is the product of its boundary with the fundamental form. -/
theorem capBoundary_d (n : ℕ) :
    toMoore _ (capBoundary W ι p n) (capBoundary_factors W ι p n) ≫
        (mooreChains (coefficientSpace W ι p)).d (n + 1) n =
      ((cycleComplex W (n + p)).map ((Functor.whiskeringLeft _ _ (ModuleCat.{u} k)).obj ι)).f ≫
        toMoore _ (fundamentalProduct W ι p n) (fundamentalProduct_factors W ι p n) := by
  refine (cancel_mono (mooreSimplex (coefficientSpace W ι p) n)).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (d_mooreSimplex _ n)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine (congrArg (· ≫ (coefficientSpace W ι p).δ 0) (toMoore_simplex _ _ _)).trans ?_
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (toMoore_simplex _ _ _)).symm
  refine NatTrans.ext (funext fun j => ModuleCat.hom_ext (LinearMap.ext fun w =>
    Subtype.ext ((capLinear_face n 0 w).trans ((if_pos rfl).trans ?_))))
  rfl

/-- Products with the fundamental form are cycles. -/
theorem fundamentalProduct_d (n : ℕ) :
    toMoore _ (fundamentalProduct W ι p n) (fundamentalProduct_factors W ι p n) ≫
      (mooreChains (coefficientSpace W ι p)).d n
        ((ComplexShape.down ℕ).next n) = 0 := by
  cases n with
  | zero =>
    exact (congrArg
      (toMoore _ (fundamentalProduct W ι p 0) (fundamentalProduct_factors W ι p 0) ≫ ·)
      (HomologicalComplex.shape _ _ _ (by simp))).trans comp_zero
  | succ m =>
    rw [ChainComplex.next_nat_succ m, ← cancel_mono (mooreSimplex (coefficientSpace W ι p) m),
      zero_comp, Category.assoc, d_mooreSimplex, toMoore_simplex_assoc, fundamentalProduct_δ]

/-- The normalised chains of the space, from the homology with coefficients. -/
def toMooreChains (n : ℕ) :
    ((cycleComplex W (n + p)).map ((Functor.whiskeringLeft _ _ (ModuleCat.{u} k)).obj ι)) ⟶
      (mooreChains (coefficientSpace W ι p)).sc' (n + 1) n
        ((ComplexShape.down ℕ).next n) :=
  homToSc' (toMoore _ (capBoundary W ι p n) (capBoundary_factors W ι p n))
    (toMoore _ (fundamentalProduct W ι p n) (fundamentalProduct_factors W ι p n))
    (capBoundary_d W ι p n) (fundamentalProduct_d W ι p n)

variable {W ι p}

/-- Normalised chains are cycles of degree `p` killed by the faces other than the zeroth. -/
theorem mooreSimplex_faces {n : ℕ} (j : J)
    (x : ((mooreChains (coefficientSpace W ι p)).X (n + 1)).obj j)
    (i : Fin (n + 2)) (hi : i ≠ 0) :
    faceChain (ι.obj j) W i ((mooreSimplex (coefficientSpace W ι p) (n + 1)).app j x).1 = 0 := by
  obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hi
  exact congrArg Subtype.val
    (congr(($(mooreSimplex_δ_succ (coefficientSpace W ι p) i)).app j x))

variable (W ι p) [Algebra ℚ k]

/-- The comparison is an isomorphism on homology. -/
theorem quasiIso_toMooreChains (n : ℕ) : ShortComplex.QuasiIso (toMooreChains W ι p n) := by
  let G := coefficientSpace W ι p
  let N := mooreChains G
  have hτ : ∀ (j : J) (z : chainCycles W (ι.obj j) (n + p)),
      ((mooreSimplex G n).app j ((toMooreChains W ι p n).τ₂.app j z)).1 =
        fundamentalForm (ι.obj j) n • constantChain (ι.obj j) W n z.1 := fun j z =>
    congrArg Subtype.val (congr(($(toMoore_simplex G (fundamentalProduct W ι p n)
      (fundamentalProduct_factors W ι p n))).app j z))
  have hd : ∀ (j : J) (b : (N.X (n + 1)).obj j),
      ((mooreSimplex G n).app j ((N.d (n + 1) n).app j b)).1 =
        faceChain (ι.obj j) W 0 ((mooreSimplex G (n + 1)).app j b).1 := fun j b =>
    congrArg Subtype.val (congr(($(d_mooreSimplex G n)).app j b))
  refine quasiIso_of_pointwise _ (fun j y hy => ?_) fun j z _ b hb => ?_
  · let v := (mooreSimplex G n).app j y
    have hv : IsFacelessChain (ι.obj j) W v.1 := by
      cases n with
      | zero => exact fun i => trivial
      | succ m =>
        refine isFacelessChain_iff.2 fun i => ?_
        rcases eq_or_ne i 0 with rfl | hi
        · have hm : (ComplexShape.down ℕ).next (m + 1) = m := ChainComplex.next_nat_succ m
          have hy' : (N.d (m + 1) m).app j y = 0 := by
            change (N.d (m + 1) ((ComplexShape.down ℕ).next (m + 1))).app j y = 0
              at hy
            rw [hm] at hy
            exact hy
          refine (congrArg Subtype.val (congr(($(d_mooreSimplex G m)).app j y))).symm.trans ?_
          change ((mooreSimplex G m).app j ((N.d (m + 1) m).app j y)).1 = 0
          rw [hy', map_zero]
          rfl
        · exact mooreSimplex_faces j y i hi
    obtain ⟨z, hz, h, hh, hhf, e⟩ := exists_class v.2 hv
    obtain ⟨H, hH, hH₀, hHf⟩ := exists_capChain hh hhf
    have hz' : z ∈ chainCycles W (ι.obj j) (n + p) := by rwa [add_comm]
    obtain ⟨b, hb⟩ := exists_mooreSimplex_eq G j
      (⟨chainD W (formsLevel (ι.obj j) (n + 1)) H, chainD_mem_cycles W hH⟩ :
        (G _⦋n + 1⦌).obj j) fun i => Subtype.ext ((chainMap_chainD W _ H).trans
          ((congrArg (chainD W (formsLevel (ι.obj j) n)) (hHf _ (Fin.succ_ne_zero i))).trans
            (map_zero _)))
    refine ⟨⟨z, hz'⟩, rfl, -b, mooreSimplex_app_injective G n j (Subtype.ext ?_)⟩
    refine (congrArg Subtype.val (map_sub ((mooreSimplex G n).app j).hom _ _)).trans ?_
    change ((mooreSimplex G n).app j ((toMooreChains W ι p n).τ₂.app j ⟨z, hz'⟩)).1 - v.1 =
      ((mooreSimplex G n).app j ((N.d (n + 1) n).app j (-b))).1
    refine (congrArg (· - v.1) (hτ j ⟨z, hz'⟩)).trans (Eq.trans ?_ (hd j (-b)).symm)
    refine Eq.trans ?_ (congrArg (fun t : (G _⦋n + 1⦌).obj j => faceChain (ι.obj j) W 0 t.1)
      (map_neg ((mooreSimplex G (n + 1)).app j).hom b)).symm
    refine Eq.trans ?_ (map_neg (faceChain (ι.obj j) W 0) _).symm
    refine Eq.trans ?_ (congrArg (fun t : (G _⦋n + 1⦌).obj j => -faceChain (ι.obj j) W 0 t.1)
      hb).symm
    rw [chainMap_chainD, hH₀, e]
    abel
  · let B := (mooreSimplex G (n + 1)).app j b
    obtain ⟨Y, hY, hYf, hdY⟩ := exists_horn_chain_primitive B.2.1
      (fun i hi => mooreSimplex_faces j b i hi) B.2.2
    have e : fundamentalForm (ι.obj j) n • constantChain (ι.obj j) W n z.1 =
        faceChain (ι.obj j) W 0 B.1 :=
      ((hτ j z).symm.trans (congrArg (fun t => ((mooreSimplex G n).app j t).1) hb)).trans (hd j b)
    obtain ⟨w, hw, hdw⟩ := exists_boundary_of_fundamental z.2 (n := n)
      (h := faceChain (ι.obj j) W 0 Y)
      (by convert chainMap_mem W (faceHom (ι.obj j) (0 : Fin (n + 2))) hY using 2; ring)
      (isFacelessChain_face_zero hYf) (by rw [← chainMap_chainD, hdY, e])
    exact ⟨⟨w, hw⟩, Subtype.ext hdw.symm⟩

/-- **The homology of the space of maps from a cell** is the homology with coefficients, shifted
by the degree of the cell. -/
def coefficientSpaceHomologyIso (n : ℕ) :
    ((cycleComplex W (n + p)).map
        ((Functor.whiskeringLeft _ _ (ModuleCat.{u} k)).obj ι)).homology ≅
      (mooreChains (coefficientSpace W ι p)).homology n :=
  homologyIsoOfSc' (toMooreChains W ι p n) (quasiIso_toMooreChains W ι p n)

end DerivedGeometry.RanContractible

end
