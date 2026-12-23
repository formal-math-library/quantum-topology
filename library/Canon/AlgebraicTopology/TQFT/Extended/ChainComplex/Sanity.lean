import Canon.AlgebraicTopology.TQFT.Extended.ChainComplex

open CategoryTheory MonoidalCategory ClosedOrientedManifold

noncomputable section

universe u v w

variable {k : Type v} [Field k] {n : ℕ} {C : OrientedBordismCategory.{u} n}

namespace NaiveChainTFT

variable {S : DisjointUnionMonoidal C} (Z : NaiveChainTFT k S)

/-- `Z(∅)` is nonzero in degree `0` (it is `k[0]`). -/
theorem nontrivial_obj_tensorUnit_X_zero : Nontrivial ((Z.toFunctor.obj (𝟙_ S.Cob)).X 0) := by
  have : Nontrivial (𝟙_ (ModuleCat.{v} k)) := inferInstanceAs (Nontrivial k)
  exact ((HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 (𝟙_ (ModuleCat.{v} k))).symm ≪≫
    HomologicalComplex.Hom.isoApp Z.εIso 0).toLinearEquiv.symm.toEquiv.nontrivial

/-- `Z(∅)` vanishes in degree `1` (it is concentrated in degree `0`). -/
theorem subsingleton_obj_tensorUnit_X_one : Subsingleton ((Z.toFunctor.obj (𝟙_ S.Cob)).X 1) :=
  ModuleCat.subsingleton_of_isZero <|
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ) 0 (𝟙_ (ModuleCat.{v} k)) 1
      one_ne_zero).of_iso ((HomologicalComplex.eval _ _ 1).mapIso Z.εIso).symm

/-- Condition (iii): bordisms related by a diffeomorphism fixing the ends give equal chain maps. -/
theorem map_toClass_eq_of_diffeomorphic {M N : S.Cob} (W W' : Cobordism M N)
    (h : W.Diffeomorphic W') :
    Z.toFunctor.map (W.toClass : M ⟶ N) = Z.toFunctor.map (W'.toClass : M ⟶ N) :=
  congrArg _ (Quot.sound h)

/-- Right unit on elements: `μ(x ⊗ ε(1)) = Z(ρ⁻¹)(x)` for `x ∈ Z(M)_p`, with `1 ∈ k = k[0]_0`. -/
theorem μIso_hom_tmul_unit (M : S.Cob) (p : ℤ) (x : (Z.toFunctor.obj M).X p) :
    ((Z.μIso M (𝟙_ S.Cob)).hom.f p).hom
      ((HomologicalComplex.ιTensorObj (Z.toFunctor.obj M) (Z.toFunctor.obj (𝟙_ S.Cob)) p 0 p
        (add_zero p)).hom (x ⊗ₜ[k] (Z.εIso.hom.f 0).hom
          ((HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0
            (𝟙_ (ModuleCat.{v} k))).inv.hom (1 : k)))) =
      ((Z.toFunctor.map (ρ_ M).inv).f p).hom x := by
  have hρ : (HomologicalComplex.rightUnitor (Z.toFunctor.obj M)).inv.f p =
      (ρ_ _).inv ≫ (_ ◁ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0
        (𝟙_ (ModuleCat.{v} k))).inv) ≫
        HomologicalComplex.ιTensorObj _ _ p 0 p (add_zero p) :=
    HomologicalComplex.rightUnitor'_inv _ p
  have h2 : ((ρ_ _).inv ≫ (_ ◁ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0
        (𝟙_ (ModuleCat.{v} k))).inv) ≫ HomologicalComplex.ιTensorObj _ _ p 0 p (add_zero p)) ≫
      (HomologicalComplex.tensorHom (𝟙 (Z.toFunctor.obj M)) Z.εIso.hom).f p =
      (ρ_ ((Z.toFunctor.obj M).X p)).inv ≫ ((Z.toFunctor.obj M).X p ◁
        ((HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0
          (𝟙_ (ModuleCat.{v} k))).inv ≫ Z.εIso.hom.f 0)) ≫
        HomologicalComplex.ιTensorObj (Z.toFunctor.obj M) (Z.toFunctor.obj (𝟙_ S.Cob)) p 0 p
          (add_zero p) := by
    simp only [Category.assoc, HomologicalComplex.ι_mapBifunctorMap, curriedTensor_map_app,
      curriedTensor_obj_map, HomologicalComplex.id_f, id_whiskerRight,
      MonoidalCategory.whiskerLeft_comp]
    rfl
  rw [← Z.right_unitality M, HomologicalComplex.comp_f, HomologicalComplex.comp_f, hρ,
    ← Category.assoc, h2]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.rightUnitor_inv_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply]

/-- Associativity read through `Z(α⁻¹)`: `μ(μ(x ⊗ y) ⊗ z) = Z(α⁻¹)(μ(x ⊗ μ(y ⊗ z)))`. -/
theorem μIso_hom_μIso_hom_tmul (M N L : S.Cob) (p q r : ℤ) (x : (Z.toFunctor.obj M).X p)
    (y : (Z.toFunctor.obj N).X q) (z : (Z.toFunctor.obj L).X r) :
    ((Z.μIso (M ⊗ N) L).hom.f (p + q + r)).hom
      ((HomologicalComplex.ιTensorObj (Z.toFunctor.obj (M ⊗ N)) (Z.toFunctor.obj L) (p + q) r _
        rfl).hom
        (((Z.μIso M N).hom.f (p + q)).hom
          ((HomologicalComplex.ιTensorObj (Z.toFunctor.obj M) (Z.toFunctor.obj N) p q _ rfl).hom
            (x ⊗ₜ[k] y)) ⊗ₜ[k] z)) =
    ((Z.toFunctor.map (α_ M N L).inv).f (p + q + r)).hom
      (((Z.μIso M (N ⊗ L)).hom.f (p + q + r)).hom
        ((HomologicalComplex.ιTensorObj (Z.toFunctor.obj M) (Z.toFunctor.obj (N ⊗ L)) p (q + r) _
          (add_assoc p q r).symm).hom
          (x ⊗ₜ[k] ((Z.μIso N L).hom.f (q + r)).hom
            ((HomologicalComplex.ιTensorObj (Z.toFunctor.obj N) (Z.toFunctor.obj L) q r _
              rfl).hom (y ⊗ₜ[k] z))))) := by
  rw [← Z.associativity]
  conv_rhs => rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.comp_f,
    Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.comp_id]

end NaiveChainTFT

namespace ChainComplex.internalHom

open CochainComplex.HomComplex

variable {B X Y : ChainComplex (ModuleCat.{v} k) ℤ}

/-- A chain map `B ⊗ X → Y` adjoint to a given `γ : B → Map(X, Y)` is unique. -/
theorem IsAdjunct.unique {γ : B ⟶ internalHom X Y} {δ δ' : HomologicalComplex.tensorObj B X ⟶ Y}
    (h : IsAdjunct γ δ) (h' : IsAdjunct γ δ') : δ = δ' := by
  ext m : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q hpq => ?_
  refine ModuleCat.MonoidalCategory.tensor_ext fun b x => ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  exact (h p q m hpq b x).trans (h' p q m hpq b x).symm

/-- The only chain map adjoint to `γ = 0` is `δ = 0`. -/
theorem IsAdjunct.eq_zero {δ : HomologicalComplex.tensorObj B X ⟶ Y}
    (h : IsAdjunct (0 : B ⟶ internalHom X Y) δ) : δ = 0 :=
  h.unique fun p q m hpq b x => by
    have hz : ((0 : B ⟶ internalHom X Y).f p).hom b =
        (0 : Cochain ((cochainComplexEquivalence (ModuleCat.{v} k)).functor.obj X)
          ((cochainComplexEquivalence (ModuleCat.{v} k)).functor.obj Y) (-p)) := rfl
    rw [internalHom.component, hz, Cochain.zero_v, HomologicalComplex.zero_f, ModuleCat.hom_zero,
      LinearMap.zero_apply]
    exact (map_zero (Y.XIsoOfEq (neg_neg m)).hom.hom).symm

variable (X) in
/-- Helper chain map `γ : k[0] → Map(X, X)`, `1 ↦ 𝟙_X` (the degree-`0` cycle of the identity). -/
def unitToSelf :
    HomologicalComplex.tensorUnit (ModuleCat.{v} k) (ComplexShape.down ℤ) ⟶ internalHom X X :=
  HomologicalComplex.mkHomFromSingle (show 𝟙_ (ModuleCat.{v} k) ⟶ _ from
    ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (Cochain.ofHom
      (𝟙 ((cochainComplexEquivalence (ModuleCat.{v} k)).functor.obj X)))))
    fun j _ => by
      ext1
      refine LinearMap.ext_ring ?_
      change δ (-0) (-j) ((1 : k) • Cochain.ofHom
        (𝟙 ((cochainComplexEquivalence (ModuleCat.{v} k)).functor.obj X))) = 0
      rw [one_smul]
      exact δ_ofHom (C := ModuleCat.{v} k) _

variable (X) in
/-- The left unitor `k[0] ⊗ X → X`, `1 ⊗ x ↦ x`, is adjoint to `1 ↦ 𝟙_X`, with no sign. -/
theorem isAdjunct_unitToSelf_leftUnitor :
    IsAdjunct (unitToSelf X) (HomologicalComplex.leftUnitor X).hom := by
  intro p q m h b x
  by_cases hp : p = 0
  · subst hp
    obtain rfl : m = q := by omega
    have key : HomologicalComplex.ιTensorObj (HomologicalComplex.tensorUnit (ModuleCat.{v} k)
          (ComplexShape.down ℤ)) X 0 m m h ≫ (HomologicalComplex.leftUnitor X).hom.f m =
        ((HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0
          (𝟙_ (ModuleCat.{v} k))).hom ▷ X.X m) ≫ (λ_ (X.X m)).hom := by
      rw [← cancel_epi ((λ_ (X.X m)).inv ≫ ((HomologicalComplex.singleObjXSelf
        (ComplexShape.down ℤ) 0 (𝟙_ (ModuleCat.{v} k))).inv ▷ X.X m))]
      have h1 : (HomologicalComplex.leftUnitor X).inv.f m = (λ_ (X.X m)).inv ≫
          ((HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0
            (𝟙_ (ModuleCat.{v} k))).inv ▷ X.X m) ≫
            HomologicalComplex.ιTensorObj (HomologicalComplex.tensorUnit (ModuleCat.{v} k)
              (ComplexShape.down ℤ)) X 0 m m h :=
        HomologicalComplex.leftUnitor'_inv X m
      rw [Category.assoc, Category.assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id,
        ← Category.assoc, ← Category.assoc, Category.assoc (λ_ (X.X m)).inv, ← h1,
        ← HomologicalComplex.comp_f, Iso.inv_hom_id, HomologicalComplex.id_f]
    have e := congrArg (fun g => g.hom (b ⊗ₜ[k] x)) key
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
    rw [e, ModuleCat.MonoidalCategory.whiskerRight_apply,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
    have hγ : ((unitToSelf X).f 0).hom b =
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0
          (𝟙_ (ModuleCat.{v} k))).hom.hom b • Cochain.ofHom
            (𝟙 ((cochainComplexEquivalence (ModuleCat.{v} k)).functor.obj X)) := by
      rw [unitToSelf, HomologicalComplex.mkHomFromSingle_f]
      rfl
    rw [hγ]
    simp only [internalHom.component]
    rw [Cochain.smul_v, Cochain.ofHom_v]
    change _ = (X.XIsoOfEq (neg_neg m)).hom.hom
      ((HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0
        (𝟙_ (ModuleCat.{v} k))).hom.hom b • (X.XIsoOfEq (neg_neg m)).inv.hom x)
    rw [map_smul, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id, ModuleCat.hom_id,
      LinearMap.id_apply]
  · obtain rfl : b = 0 := (ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.isZero_single_obj_X _ 0 _ p hp)).elim b 0
    rw [TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
    have hz : (0 : (internalHom X X).X p) =
      (0 : Cochain ((cochainComplexEquivalence (ModuleCat.{v} k)).functor.obj X)
        ((cochainComplexEquivalence (ModuleCat.{v} k)).functor.obj X) (-p)) := rfl
    rw [internalHom.component, hz, Cochain.zero_v]
    exact (map_zero (X.XIsoOfEq (neg_neg m)).hom.hom).symm

end ChainComplex.internalHom

namespace SSet

open Simplicial Opposite

/-- The affine extension of `g : X_0 → ℝ` to a simplicial map `X ⟶ Sing ℝ`, sending
`σ ∈ X_n` to `t ↦ ∑ᵢ tᵢ g(vᵢ σ)` with `vᵢ σ` the `i`-th vertex of `σ`. -/
def toSSetRealOfVertex (X : SSet.{v}) (g : X _⦋0⦌ → ℝ) :
    X ⟶ TopCat.toSSet.obj (TopCat.of (ULift.{v} ℝ)) where
  app n := TypeCat.ofHom fun σ => (TopCat.toSSetObjEquiv _ n).symm
    ⟨fun t => ULift.up (∑ i, t i * g (X.map (SimplexCategory.const ⦋0⦌ n.unop i).op σ)), by
      refine continuous_uliftUp.comp (continuous_finsetSum _ fun i _ => ?_)
      exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const⟩
  naturality n m f := by
    rw [← Quiver.Hom.op_unop f]
    ext σ
    apply (TopCat.toSSetObjEquiv _ m).injective
    change (TopCat.toSSetObjEquiv _ m) ((TopCat.toSSetObjEquiv _ m).symm _) =
      (TopCat.toSSetObjEquiv _ m) ((TopCat.toSSet.obj _).map f.unop.op
        ((TopCat.toSSetObjEquiv _ n).symm _))
    rw [TopCat.toSSetObjEquiv_symm_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    ext t : 1
    change ULift.up _ = ULift.up _
    congr 1
    classical
    have hv : ∀ j, X.map (SimplexCategory.const ⦋0⦌ m.unop j).op (X.map f.unop.op σ) =
        X.map (SimplexCategory.const ⦋0⦌ n.unop (f.unop.toOrderHom j)).op σ := fun j => by
      rw [← Functor.map_comp_apply, ← SimplexCategory.const_comp]
      rfl
    change ∑ j, t j * g (X.map (SimplexCategory.const ⦋0⦌ m.unop j).op (X.map f.unop.op σ)) =
      ∑ i, (stdSimplex.map f.unop.toOrderHom t) i *
        g (X.map (SimplexCategory.const ⦋0⦌ n.unop i).op σ)
    simp only [hv, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
    refine (Finset.sum_fiberwise Finset.univ f.unop.toOrderHom _).symm.trans
      (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_)
    rw [(Finset.mem_filter.1 hj).2]

/-- The map `|X| → ℝ` adjoint to `toSSetRealOfVertex X g` takes the value `g x` at the
vertex of `x ∈ X_0`. -/
theorem toSSetRealOfVertex_adj_vertex (X : SSet.{v}) (g : X _⦋0⦌ → ℝ) (x : X _⦋0⦌) :
    ((sSetTopAdj.homEquiv X _).symm (X.toSSetRealOfVertex g)
      (SSet.toTop.map (SSet.yonedaEquiv.symm x) default)).down = g x := by
  have h := sSetTopAdj_homEquiv_stdSimplex_zero (SSet.toTop.map (SSet.yonedaEquiv.symm x) ≫
    (sSetTopAdj.homEquiv X _).symm (X.toSSetRealOfVertex g))
  rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply] at h
  have h2 := congrArg TopCat.toSSetObj₀Equiv (congrArg SSet.yonedaEquiv h)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply] at h2
  rw [← ConcreteCategory.comp_apply, ← h2, TopCat.toSSetObj₀Equiv_apply]
  change ((TopCat.toSSetObjEquiv (TopCat.of (ULift.{v} ℝ)) (op ⦋0⦌))
    ((TopCat.toSSetObjEquiv _ _).symm _) default).down = g x
  rw [Equiv.apply_symm_apply]
  change ∑ i, (default : _root_.stdSimplex ℝ (Fin 1)) i *
    g (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ i).op x) = g x
  rw [Fin.sum_univ_one, stdSimplex.eq_one_of_unique, one_mul,
    show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
    Functor.map_id_apply]

/-- Distinct `0`-simplices of a simplicial set have distinct realisations: `x ↦ |x|(pt)` is
injective on `X_0`. -/
theorem toTop_map_yonedaEquiv_symm_default_injective (X : SSet.{v}) :
    Function.Injective fun x : X _⦋0⦌ => SSet.toTop.map (SSet.yonedaEquiv.symm x) default := by
  intro x y hxy
  classical
  by_contra hne
  have hx := X.toSSetRealOfVertex_adj_vertex (fun z => if z = x then (1 : ℝ) else 0) x
  have hy := X.toSSetRealOfVertex_adj_vertex (fun z => if z = x then (1 : ℝ) else 0) y
  dsimp only at hxy
  rw [hxy, hy, if_neg (Ne.symm hne), if_pos rfl] at hx
  exact zero_ne_one hx

end SSet

namespace ChainComplex

variable (k) in
/-- Helper complex: `k` in every degree, `d = id : U_0 → U_{-1}`, every other differential zero. -/
def idAtZero : ChainComplex (ModuleCat.{v} k) ℤ where
  X _ := ModuleCat.of k k
  d i j := if i = 0 ∧ j = -1 then 𝟙 _ else 0
  shape i j h := if_neg (by simp only [ComplexShape.down_Rel] at h; omega)
  d_comp_d' i j l _ _ := by
    by_cases hij : i = 0 ∧ j = -1
    · rw [if_neg (show ¬(j = 0 ∧ l = -1) by omega), Limits.comp_zero]
    · rw [if_neg hij, Limits.zero_comp]

/-- `τ_{≥0}` takes cycles in degree `0`: for `U_0 → U_{-1}` the identity, `(τ_{≥0} U)_0 = 0`. -/
theorem subsingleton_connectiveCover_idAtZero_X_zero :
    Subsingleton ((idAtZero k).connectiveCover.X 0) := by
  let K := (cochainComplexEquivalence (ModuleCat.{v} k)).functor.obj (idAtZero k)
  have hb : ComplexShape.embeddingDownNat.BoundaryLE 0 :=
    ComplexShape.embeddingDownNat.boundaryLE (k' := 1)
      (by simp only [ComplexShape.embeddingDownNat_f, Nat.cast_zero, neg_zero,
        ComplexShape.up_Rel, zero_add])
      (fun i h => by simp only [ComplexShape.embeddingDownNat_f] at h; omega)
  have hd : ∀ y : K.X 0, (K.d 0 1).hom y = y := fun y => by
    change (if (-0 : ℤ) = 0 ∧ (-1 : ℤ) = -1 then 𝟙 (ModuleCat.of k k) else 0).hom y = y
    rw [if_pos ⟨neg_zero, rfl⟩]
    rfl
  have : Subsingleton (K.cycles 0) := ⟨fun z z' => (ModuleCat.mono_iff_injective (K.iCycles 0)).1
    inferInstance (by
      rw [← hd ((K.iCycles 0).hom z), ← hd ((K.iCycles 0).hom z'), ← LinearMap.comp_apply,
        ← LinearMap.comp_apply, ← ModuleCat.hom_comp, K.iCycles_d]
      rfl)⟩
  exact (K.truncLE'XIsoCycles ComplexShape.embeddingDownNat (i := 0) (i' := 0)
    (by simp only [ComplexShape.embeddingDownNat_f, Nat.cast_zero, neg_zero])
    hb).toLinearEquiv.toEquiv.subsingleton

/-- `(τ_{≥0} U)_1 = U_1`: nonzero for `U = idAtZero k`. -/
theorem nontrivial_connectiveCover_idAtZero_X_one :
    Nontrivial ((idAtZero k).connectiveCover.X 1) := by
  let K := (cochainComplexEquivalence (ModuleCat.{v} k)).functor.obj (idAtZero k)
  have : Nontrivial (K.X (-1)) := inferInstanceAs (Nontrivial k)
  exact (K.truncLE'XIso ComplexShape.embeddingDownNat (i := 1) (i' := -1)
    (by simp only [ComplexShape.embeddingDownNat_f, Nat.cast_one])
    (ComplexShape.embeddingDownNat.not_boundaryLE_prev (j := 0)
      (by simp only [ComplexShape.down_Rel, zero_add]))
    ).toLinearEquiv.toEquiv.nontrivial

/-- `K(U)` is nonempty: it has the vertex of `0 ∈ Z_0(U)`. -/
theorem nonempty_eilenbergMacLaneSpace (U : ChainComplex (ModuleCat.{v} k) ℤ) :
    Nonempty U.eilenbergMacLaneSpace :=
  ⟨eilenbergMacLaneSpace.vertex 0⟩

/-- `K(0)` is a point: for the zero complex the Dold–Kan simplicial module is `Δ[0]`. -/
theorem subsingleton_eilenbergMacLaneSpace_of_isZero {U : ChainComplex (ModuleCat.{v} k) ℤ}
    (hU : Limits.IsZero U) : Subsingleton U.eilenbergMacLaneSpace := by
  let K := (cochainComplexEquivalence (ModuleCat.{v} k)).functor.obj U
  have hK : ∀ j, Limits.IsZero (K.X j) := fun j => (HomologicalComplex.eval _ _ (-j)).map_isZero hU
  have hC : ∀ i, Limits.IsZero (U.connectiveCover.X i) := fun i => by
    by_cases hb : ComplexShape.embeddingDownNat.BoundaryLE i
    · exact (Limits.IsZero.of_mono (K.iCycles _) (hK _)).of_iso
        (K.truncLE'XIsoCycles ComplexShape.embeddingDownNat rfl hb)
    · exact (hK _).of_iso (K.truncLE'XIso ComplexShape.embeddingDownNat rfl hb)
  have hS : ∀ n, Subsingleton ((AlgebraicTopology.DoldKan.Γ₀.obj U.connectiveCover ⋙
      forget (ModuleCat.{v} k)).obj n) := fun n => by
    refine ModuleCat.subsingleton_of_isZero ?_
    rw [Limits.IsZero.iff_id_eq_zero]
    exact Limits.Sigma.hom_ext _ _ fun A => (hC _).eq_of_src _ _
  let e : AlgebraicTopology.DoldKan.Γ₀.obj U.connectiveCover ⋙ forget (ModuleCat.{v} k) ≅
      SSet.stdSimplex.obj (SimplexCategory.mk 0) :=
    { hom := SSet.stdSimplex.isTerminalObj₀.from _
      inv := SSet.yonedaEquiv.symm 0
      hom_inv_id := by
        ext n x
        exact Subsingleton.elim _ _
      inv_hom_id := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  exact (TopCat.homeoOfIso (SSet.toTop.mapIso e)).injective.subsingleton

section CycleOfHom

open CochainComplex.HomComplex

/-- Distinct `0`-cycles give distinct vertices: `vertex : Z_0(U) → K(U)` is injective. -/
theorem eilenbergMacLaneSpace.vertex_injective (U : ChainComplex (ModuleCat.{v} k) ℤ) :
    Function.Injective (eilenbergMacLaneSpace.vertex (U := U)) := by
  intro z z' h
  have hι : Function.Injective
      ((AlgebraicTopology.DoldKan.Γ₀.splitting U.connectiveCover).ι 0).hom :=
    (ModuleCat.mono_iff_injective _).1 (inferInstanceAs (Mono (Limits.Sigma.ι _ _)))
  exact hι (SSet.toTop_map_yonedaEquiv_symm_default_injective _ h)

/-- `cycleOfHom f`, read in `Z_0(Map(V, W)) ⊆ Map(V, W)_0`, is the degree-`0` cochain of `f`. -/
theorem internalHom.iCycles_truncLE'XIsoCycles_hom_cycleOfHom
    {V W : ChainComplex (ModuleCat.{v} k) ℤ} (f : V ⟶ W)
    (hi : ComplexShape.embeddingDownNat.f 0 = 0)
    (hb : ComplexShape.embeddingDownNat.BoundaryLE 0) :
    (((cochainComplexEquivalence (ModuleCat.{v} k)).functor.obj (internalHom V W)).iCycles 0).hom
      ((((cochainComplexEquivalence (ModuleCat.{v} k)).functor.obj
        (internalHom V W)).truncLE'XIsoCycles ComplexShape.embeddingDownNat hi hb).hom.hom
          (internalHom.cycleOfHom f)) =
      Cochain.ofHom ((cochainComplexEquivalence (ModuleCat.{v} k)).functor.map f) := by
  rw [internalHom.cycleOfHom]
  dsimp only
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, Iso.inv_hom_id_assoc, ← ModuleCat.comp_apply]
  refine (ConcreteCategory.congr_hom (HomologicalComplex.liftCycles_i
    ((cochainComplexEquivalence (ModuleCat.{v} k)).functor.obj (internalHom V W))
    (A := ModuleCat.of k k) (i := 0) (ModuleCat.ofHom (LinearMap.toSpanSingleton k _
      (Cochain.ofHom ((cochainComplexEquivalence (ModuleCat.{v} k)).functor.map f)))) 1 _ _)
    (1 : k)).trans ?_
  exact one_smul k _

/-- Distinct chain maps give distinct `0`-cycles of `Map(V, W)`. -/
theorem internalHom.cycleOfHom_injective (V W : ChainComplex (ModuleCat.{v} k) ℤ) :
    Function.Injective (internalHom.cycleOfHom (V := V) (W := W)) := by
  intro f g h
  have hi : ComplexShape.embeddingDownNat.f 0 = 0 := by
    simp only [ComplexShape.embeddingDownNat_f, Nat.cast_zero, neg_zero]
  have hb : ComplexShape.embeddingDownNat.BoundaryLE 0 :=
    ComplexShape.embeddingDownNat.boundaryLE (k' := 1)
      (by simp only [ComplexShape.embeddingDownNat_f, Nat.cast_zero, neg_zero,
        ComplexShape.up_Rel, zero_add])
      (fun i h => by simp only [ComplexShape.embeddingDownNat_f] at h; omega)
  have e := iCycles_truncLE'XIsoCycles_hom_cycleOfHom f hi hb
  rw [h, iCycles_truncLE'XIsoCycles_hom_cycleOfHom g hi hb] at e
  exact ((cochainComplexEquivalence (ModuleCat.{v} k)).functor.map_injective
    (Cochain.ofHom_injective e)).symm

/-- The `0`-cycle of `𝟙 V` is nonzero when `V` is not the zero complex. -/
theorem internalHom.cycleOfHom_id_ne_zero {V : ChainComplex (ModuleCat.{v} k) ℤ}
    (hV : ¬ Limits.IsZero V) : internalHom.cycleOfHom (𝟙 V) ≠ 0 := by
  intro h
  have hi : ComplexShape.embeddingDownNat.f 0 = 0 := by
    simp only [ComplexShape.embeddingDownNat_f, Nat.cast_zero, neg_zero]
  have hb : ComplexShape.embeddingDownNat.BoundaryLE 0 :=
    ComplexShape.embeddingDownNat.boundaryLE (k' := 1)
      (by simp only [ComplexShape.embeddingDownNat_f, Nat.cast_zero, neg_zero,
        ComplexShape.up_Rel, zero_add])
      (fun i h => by simp only [ComplexShape.embeddingDownNat_f] at h; omega)
  have e := iCycles_truncLE'XIsoCycles_hom_cycleOfHom (𝟙 V) hi hb
  have e' : Cochain.ofHom ((cochainComplexEquivalence (ModuleCat.{v} k)).functor.map (𝟙 V)) =
      Cochain.ofHom ((cochainComplexEquivalence (ModuleCat.{v} k)).functor.map 0) := by
    rw [Functor.map_zero, Cochain.ofHom_zero, ← e, h]
    exact (congrArg _ (map_zero _)).trans (map_zero _)
  exact hV ((Limits.IsZero.iff_id_eq_zero V).2
    ((cochainComplexEquivalence (ModuleCat.{v} k)).functor.map_injective
      (Cochain.ofHom_injective e')))

/-- Distinct chain maps `V → W` give distinct vertices of `K(Map(V, W))`. -/
theorem eilenbergMacLaneSpace.vertex_cycleOfHom_injective
    (V W : ChainComplex (ModuleCat.{v} k) ℤ) :
    Function.Injective fun f : V ⟶ W => eilenbergMacLaneSpace.vertex (internalHom.cycleOfHom f) :=
  (vertex_injective _).comp (internalHom.cycleOfHom_injective V W)

end CycleOfHom

end ChainComplex

namespace TopologicalChainCategory

open ChainComplex

variable (T : TopologicalChainCategory k)

/-- The identity point of `V` is the composite of two copies of the vertex of `𝟙 V`. -/
theorem eId_eq_eComp (V : ChainComplex (ModuleCat.{v} k) ℤ) :
    T.toEnriched.id V PUnit.unit = T.toEnriched.comp V V V
      ((T.homIso V V).inv (eilenbergMacLaneSpace.vertex (internalHom.cycleOfHom (𝟙 V))),
        (T.homIso V V).inv (eilenbergMacLaneSpace.vertex (internalHom.cycleOfHom (𝟙 V)))) := by
  apply (TopCat.homeoOfIso (T.homIso V V)).injective
  change (T.homIso V V).hom _ = (T.homIso V V).hom _
  rw [T.homIso_id, T.homIso_comp, Category.comp_id]

/-- Composing the vertices of `f`, `g`, `h` (first `f` and `g`) gives the vertex of `f ≫ g ≫ h`. -/
theorem homIso_eComp_eComp {U V W Y : ChainComplex (ModuleCat.{v} k) ℤ} (f : U ⟶ V) (g : V ⟶ W)
    (h : W ⟶ Y) : (T.homIso U Y).hom (T.toEnriched.comp U W Y
      (T.toEnriched.comp U V W
        ((T.homIso U V).inv (eilenbergMacLaneSpace.vertex (internalHom.cycleOfHom f)),
          (T.homIso V W).inv (eilenbergMacLaneSpace.vertex (internalHom.cycleOfHom g))),
        (T.homIso W Y).inv (eilenbergMacLaneSpace.vertex (internalHom.cycleOfHom h)))) =
      eilenbergMacLaneSpace.vertex (internalHom.cycleOfHom (f ≫ g ≫ h)) := by
  have : T.toEnriched.comp U V W
      ((T.homIso U V).inv (eilenbergMacLaneSpace.vertex (internalHom.cycleOfHom f)),
        (T.homIso V W).inv (eilenbergMacLaneSpace.vertex (internalHom.cycleOfHom g))) =
      (T.homIso U W).inv (eilenbergMacLaneSpace.vertex (internalHom.cycleOfHom (f ≫ g))) := by
    rw [← T.homIso_comp, ← ConcreteCategory.comp_apply, Iso.hom_inv_id, TopCat.id_app]
  rw [this, T.homIso_comp, Category.assoc]

end TopologicalChainCategory

namespace OrientedManifoldChainComplex

open Manifold
open scoped ContDiff

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)

variable (D : OrientedManifoldChainComplex.{u})

/-- A `1`-manifold with empty boundary is a cycle: `∂[W] = 0` in `C_0` (`Z_1` ⊇ closed classes). -/
theorem boundary_cls_eq_zero_of_isEmpty {E Y : ClosedOrientedManifold.{u} 0} (h : IsEmpty E)
    (W : Cobordism E Y) (hY : IsEmpty Y) : D.boundary 0 (D.cls h W) = 0 := by
  rw [D.boundary_cls_zero, D.cls₀_eq_zero_iff]
  exact hY

/-- Bordisms `W₁`, `W₂` whose boundaries `Y₁`, `Y₂` are both orientation-preservingly
diffeomorphic to the same closed manifold `W'` (on the corner model) have the same `∂`-class. -/
theorem boundary_cls_eq_boundary_cls {m : ℕ} {E₁ Y₁ E₂ Y₂ : ClosedOrientedManifold.{u} (m + 1)}
    (h₁ : IsEmpty E₁) (W₁ : Cobordism E₁ Y₁) (h₂ : IsEmpty E₂) (W₂ : Cobordism E₂ Y₂)
    {E' Y' : ClosedOrientedManifold.{u} m} (h' : IsEmpty E') (hY' : IsEmpty Y')
    (W' : Cobordism E' Y') (φ₁ : Diffeomorph (𝓡 (m + 1)) (𝓑 m) Y₁ W'.W ∞)
    (hφ₁ : ∀ x (b : Module.Basis (Fin (m + 1)) ℝ (TangentSpace (𝓡 (m + 1)) x))
      (b' : Module.Basis (Fin (m + 1)) ℝ (TangentSpace (𝓑 m) (φ₁ x))),
      (∀ i, b' i = mfderiv (𝓡 (m + 1)) (𝓑 m) φ₁ x (b i)) →
        (b.orientation = Y₁.orientation.toFun x ↔ b'.orientation = W'.orientation.toFun (φ₁ x)))
    (φ₂ : Diffeomorph (𝓡 (m + 1)) (𝓑 m) Y₂ W'.W ∞)
    (hφ₂ : ∀ x (b : Module.Basis (Fin (m + 1)) ℝ (TangentSpace (𝓡 (m + 1)) x))
      (b' : Module.Basis (Fin (m + 1)) ℝ (TangentSpace (𝓑 m) (φ₂ x))),
      (∀ i, b' i = mfderiv (𝓡 (m + 1)) (𝓑 m) φ₂ x (b i)) →
        (b.orientation = Y₂.orientation.toFun x ↔ b'.orientation = W'.orientation.toFun (φ₂ x))) :
    D.boundary (m + 1) (D.cls h₁ W₁) = D.boundary (m + 1) (D.cls h₂ W₂) := by
  rw [D.boundary_cls_succ h₁ W₁ h' hY' W' φ₁ hφ₁, D.boundary_cls_succ h₂ W₂ h' hY' W' φ₂ hφ₂]

end OrientedManifoldChainComplex

