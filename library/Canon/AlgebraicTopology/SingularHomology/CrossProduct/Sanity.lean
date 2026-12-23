import Canon.AlgebraicTopology.SingularHomology.CrossProduct

open CategoryTheory Limits Simplicial
open scoped MonoidalCategory TensorProduct

universe u

noncomputable section

namespace TopCat.CrossProductSanity

variable (R : Type u) [CommRing R]

/-- The augmentation `ε : S_n(X; R) → R`, `σ ↦ 1` on every singular `n`-simplex. -/
def aug (X : TopCat.{u}) (n : ℕ) : ((singularChainComplex R).obj X).X n ⟶ ModuleCat.of R R :=
  Sigma.desc fun _ : (toSSet.obj X) _⦋n⦌ => 𝟙 (ModuleCat.of R R)

/-- The one-point space. -/
abbrev pt : TopCat.{u} := TopCat.of PUnit.{u + 1}

/-- The unique singular `0`-simplex of the point. -/
def ptSimplex : (toSSet.obj pt.{u}) _⦋0⦌ :=
  (toSSetObjEquiv _ _).symm (ContinuousMap.const _ PUnit.unit)

/-- The constant singular `n`-simplex `Δ^n → X` at a point `x : X`. -/
def constSimplex {X : TopCat.{u}} (x : X) (n : ℕ) : (toSSet.obj X) _⦋n⦌ :=
  (toSSetObjEquiv _ _).symm (ContinuousMap.const _ x)

/-- The map `pt → X` at a point `x : X`. -/
def constMap {X : TopCat.{u}} (x : X) : pt ⟶ X := TopCat.ofHom (ContinuousMap.const _ x)

/-- The class `[σ] ∈ H_0(X; R)` of a singular `0`-simplex. -/
def cls {X : TopCat.{u}} (σ : (toSSet.obj X) _⦋0⦌) : ((singularChainComplex R).obj X).homology 0 :=
  (((singularChainComplex R).obj X).homologyπ 0).hom
    ((ChainComplex.cycles₀Iso ((singularChainComplex R).obj X)).inv.hom (simplexChain R σ))

/-- The contraction `1 ⊗ ε : (S_*X ⊗ S_*X)_0 → S_0 X`, `x ⊗ y ↦ ε(y) x`. -/
def contract (X : TopCat.{u}) : (HomologicalComplex.tensorObj ((singularChainComplex R).obj X)
    ((singularChainComplex R).obj X)).X 0 ⟶ ((singularChainComplex R).obj X).X 0 :=
  HomologicalComplex.mapBifunctorDesc fun i j h =>
    ((((singularChainComplex R).obj X).XIsoOfEq
        (show i = 0 by change i + j = 0 at h; omega)).hom ⊗ₘ
      ((((singularChainComplex R).obj X).XIsoOfEq
        (show j = 0 by change i + j = 0 at h; omega)).hom ≫ aug R X 0)) ≫ (ρ_ _).hom

variable {R}

/-- The augmentation of an elementary chain is `1`. -/
theorem aug_simplexChain {X : TopCat.{u}} {n : ℕ} (σ : (toSSet.obj X) _⦋n⦌) :
    (aug R X n).hom (simplexChain R σ) = 1 := by
  change (Sigma.ι (fun _ : (toSSet.obj X) _⦋n⦌ => ModuleCat.of R R) σ ≫
    Sigma.desc fun _ : (toSSet.obj X) _⦋n⦌ => 𝟙 (ModuleCat.of R R)).hom 1 = 1
  rw [Sigma.ι_desc]
  rfl

/-- Elementwise `ι ≫ desc = f`, on a summand of the tensor product of two complexes. -/
theorem mapBifunctorDesc_ιTensorObj_apply {K L : ChainComplex (ModuleCat.{u} R) ℕ}
    {M : ModuleCat.{u} R} {n : ℕ}
    (f : ∀ i j (_ : ComplexShape.π (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) ⟨i, j⟩ = n),
      ((MonoidalCategory.curriedTensor (ModuleCat.{u} R)).obj (K.X i)).obj (L.X j) ⟶ M)
    (i j : ℕ) (h : i + j = n) (t : K.X i ⊗ L.X j) :
    (HomologicalComplex.mapBifunctorDesc f).hom
      ((HomologicalComplex.ιTensorObj K L i j n h).hom t) = (f i j h).hom t :=
  congrArg (fun φ => φ.hom t) (HomologicalComplex.ι_mapBifunctorDesc f i j h)

/-- `iCycles ∘ (cycles₀Iso).inv = 1` elementwise. -/
theorem iCycles_cycles₀Iso_inv_apply (K : ChainComplex (ModuleCat.{u} R) ℕ) (x : K.X 0) :
    (K.iCycles 0).hom ((ChainComplex.cycles₀Iso K).inv.hom x) = x := by
  change ((ChainComplex.cycles₀Iso K).inv ≫ K.iCycles 0).hom x = x
  rw [HomologicalComplex.iCyclesIso_inv_hom_id]
  rfl

/-- The cycle-level Künneth map followed by the inclusion of cycles is `x ⊗ y`. -/
theorem cyclesTensorCycles_iCycles' (K L : ChainComplex (ModuleCat.{u} R) ℕ) (p q n : ℕ)
    (h : p + q = n) :
    HomologicalComplex.cyclesTensorCycles K L p q n h ≫
        (HomologicalComplex.tensorObj K L).iCycles n =
      (K.iCycles p ⊗ₘ L.iCycles q) ≫ HomologicalComplex.ιTensorObj K L p q n h := by
  simp [HomologicalComplex.cyclesTensorCycles]

/-- `α([x] ⊗ [y]) = [x ⊗ y]` for the Künneth map of chain complexes. -/
theorem homologyπ_tensorHom_kunnethPair' (K L : ChainComplex (ModuleCat.{u} R) ℕ) (p q n : ℕ)
    (h : p + q = n) :
    (K.homologyπ p ⊗ₘ L.homologyπ q) ≫ HomologicalComplex.kunnethPair K L p q n h =
      HomologicalComplex.cyclesTensorCycles K L p q n h ≫
        (HomologicalComplex.tensorObj K L).homologyπ n := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc]
  refine (congrArg (fun t => K.cycles p ◁ L.homologyπ q ≫ t)
    (Cofork.IsColimit.π_desc' (isColimitCoforkMapOfIsColimit
      (MonoidalCategory.tensorRight (L.homology q)) _ (K.homologyIsCokernel _ p rfl))
      _ _)).trans ?_
  exact Cofork.IsColimit.π_desc' (isColimitCoforkMapOfIsColimit
    (MonoidalCategory.tensorLeft (K.cycles p)) _ (L.homologyIsCokernel _ q rfl)) _ _

/-- The cross product of the classes of two points is the class of the point `(σ, τ)`:
`[σ] × [τ] = [(σ, τ)] ∈ H_0(X × Y; R)`. -/
theorem homologyCrossProduct_cls_cls (B : TensorToProdChainMap R) (X Y : TopCat.{u})
    (σ : (toSSet.obj X) _⦋0⦌) (τ : (toSSet.obj Y) _⦋0⦌) :
    (homologyCrossProduct R B X Y 0 0).hom (cls R σ ⊗ₜ cls R τ) = cls R (prodSimplex σ τ) := by
  have hc : (HomologicalComplex.cyclesTensorCycles ((singularChainComplex R).obj X)
      ((singularChainComplex R).obj Y) 0 0 0 rfl ≫ HomologicalComplex.cyclesMap (B.app X Y) 0).hom
      ((ChainComplex.cycles₀Iso ((singularChainComplex R).obj X)).inv.hom (simplexChain R σ) ⊗ₜ
        (ChainComplex.cycles₀Iso ((singularChainComplex R).obj Y)).inv.hom (simplexChain R τ)) =
      (ChainComplex.cycles₀Iso ((singularChainComplex R).obj (TopCat.of (X × Y)))).inv.hom
        (simplexChain R (prodSimplex σ τ)) := by
    apply (ModuleCat.mono_iff_injective
      (((singularChainComplex R).obj (TopCat.of (X × Y))).iCycles 0)).1 inferInstance
    change ((_ ≫ _) ≫ ((singularChainComplex R).obj (TopCat.of (X × Y))).iCycles 0).hom _ =
      (((singularChainComplex R).obj (TopCat.of (X × Y))).iCycles 0).hom _
    rw [Category.assoc, HomologicalComplex.cyclesMap_i, ← Category.assoc,
      cyclesTensorCycles_iCycles', iCycles_cycles₀Iso_inv_apply]
    change ((B.app X Y).f 0).hom ((HomologicalComplex.ιTensorObj ((singularChainComplex R).obj X)
      ((singularChainComplex R).obj Y) 0 0 0 rfl).hom
        ((((singularChainComplex R).obj X).iCycles 0).hom
          ((ChainComplex.cycles₀Iso ((singularChainComplex R).obj X)).inv.hom
            (simplexChain R σ)) ⊗ₜ
        (((singularChainComplex R).obj Y).iCycles 0).hom
          ((ChainComplex.cycles₀Iso ((singularChainComplex R).obj Y)).inv.hom
            (simplexChain R τ)))) = _
    rw [iCycles_cycles₀Iso_inv_apply, iCycles_cycles₀Iso_inv_apply, B.app_zero]
  change ((((singularChainComplex R).obj X).homologyπ 0 ⊗ₘ
      ((singularChainComplex R).obj Y).homologyπ 0) ≫ homologyCrossProduct R B X Y 0 0).hom
      ((ChainComplex.cycles₀Iso ((singularChainComplex R).obj X)).inv.hom (simplexChain R σ) ⊗ₜ
        (ChainComplex.cycles₀Iso ((singularChainComplex R).obj Y)).inv.hom (simplexChain R τ)) = _
  rw [homologyCrossProduct, ← Category.assoc, homologyπ_tensorHom_kunnethPair', Category.assoc,
    HomologicalComplex.homologyπ_naturality, ← Category.assoc]
  change (((singularChainComplex R).obj (TopCat.of (X × Y))).homologyπ 0).hom
    ((HomologicalComplex.cyclesTensorCycles ((singularChainComplex R).obj X)
      ((singularChainComplex R).obj Y) 0 0 0 rfl ≫ HomologicalComplex.cyclesMap (B.app X Y) 0).hom
      _) = _
  rw [hc]
  rfl

/-- The cross product in every bidegree on classes of cycles, with no sign `(-1)^{pq}`:
for `x ∈ Z_p X`, `y ∈ Z_q Y`, `[x] × [y] = [B(x ⊗ y)] ∈ H_{p+q}(X × Y; R)`. -/
theorem homologyCrossProduct_homologyπ (B : TensorToProdChainMap R) (X Y : TopCat.{u})
    (p q : ℕ) (x : ((singularChainComplex R).obj X).cycles p)
    (y : ((singularChainComplex R).obj Y).cycles q) :
    (homologyCrossProduct R B X Y p q).hom
        ((((singularChainComplex R).obj X).homologyπ p).hom x ⊗ₜ
          (((singularChainComplex R).obj Y).homologyπ q).hom y) =
      (((singularChainComplex R).obj (TopCat.of (X × Y))).homologyπ (p + q)).hom
        ((HomologicalComplex.cyclesMap (B.app X Y) (p + q)).hom
          ((HomologicalComplex.cyclesTensorCycles ((singularChainComplex R).obj X)
            ((singularChainComplex R).obj Y) p q (p + q) rfl).hom (x ⊗ₜ y))) := by
  change (((((singularChainComplex R).obj X).homologyπ p ⊗ₘ
    ((singularChainComplex R).obj Y).homologyπ q) ≫
      homologyCrossProduct R B X Y p q).hom (x ⊗ₜ y)) = _
  rw [homologyCrossProduct, ← Category.assoc, homologyπ_tensorHom_kunnethPair', Category.assoc,
    HomologicalComplex.homologyπ_naturality, ← Category.assoc]
  rfl

/-- Non-instance: over a nontrivial ring the zero family is not an Eilenberg–Zilber map
`S_*X ⊗ S_*Y → S_*(X × Y)`; the normalisation on points forbids it. -/
theorem TensorToProdChainMap.app_pt_ne_zero [Nontrivial R] (B : TensorToProdChainMap R) :
    B.app pt pt ≠ 0 := by
  intro h
  have e := B.app_zero pt pt ptSimplex ptSimplex
  rw [h] at e
  have e' := congrArg (aug R (TopCat.of (pt × pt)) 0).hom e
  simp only [HomologicalComplex.zero_f, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero] at e'
  exact zero_ne_one (e'.trans (aug_simplexChain _))

/-- The contraction `1 ⊗ ε` sends `σ ⊗ σ` to `σ` for a point `σ`. -/
theorem contract_ιTensorObj {X : TopCat.{u}} (σ : (toSSet.obj X) _⦋0⦌) :
    (contract R X).hom ((HomologicalComplex.ιTensorObj ((singularChainComplex R).obj X)
      ((singularChainComplex R).obj X) 0 0 0 rfl).hom (simplexChain R σ ⊗ₜ simplexChain R σ)) =
      simplexChain R σ := by
  rw [contract, mapBifunctorDesc_ιTensorObj_apply]
  simp
  refine (ModuleCat.MonoidalCategory.rightUnitor_hom_apply _ _).trans ?_
  exact (congrArg (fun c : R => c • simplexChain R σ) (aug_simplexChain σ)).trans (one_smul R _)

/-- `(1 ⊗ ε) ∘ τ` is the identity on `0`-chains, `σ ↦ σ ⊗ σ ↦ ε(σ) σ = σ`; so `τ`
induces the identity on `H_0` after contracting one factor. -/
theorem DiagonalApproximation.contract_app_zero (τ : DiagonalApproximation R) (X : TopCat.{u})
    (σ : (toSSet.obj X) _⦋0⦌) :
    (contract R X).hom (((τ.app X).f 0).hom (simplexChain R σ)) = simplexChain R σ := by
  rw [τ.app_zero]
  exact contract_ιTensorObj σ

/-- Non-instance: over a nontrivial ring the zero family is not a diagonal approximation. -/
theorem DiagonalApproximation.app_pt_ne_zero [Nontrivial R] (τ : DiagonalApproximation R) :
    τ.app pt ≠ 0 := by
  intro h
  have e := DiagonalApproximation.contract_app_zero τ pt ptSimplex
  rw [h] at e
  have e' := congrArg (aug R pt 0).hom e
  simp only [HomologicalComplex.zero_f, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero] at e'
  exact zero_ne_one (e'.trans (aug_simplexChain _))

/-- The constant `n`-simplex at `x` is the image of the point's constant `n`-simplex. -/
theorem toSSet_map_constSimplex {X : TopCat.{u}} (x : X) (n : ℕ) :
    (toSSet.map (constMap x)).app _ (constSimplex (X := pt) PUnit.unit n) = constSimplex x n :=
  rfl

/-- `f_*` sends the elementary chain of `σ` to the elementary chain of `f ∘ σ`. -/
theorem map_simplexChain {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ} (σ : (toSSet.obj X) _⦋n⦌) :
    (((singularChainComplex R).map f).f n).hom (simplexChain R σ) =
      simplexChain R ((toSSet.map f).app _ σ) := by
  change ((toSSet.obj X).ιChainComplex σ ≫
    (SSet.chainComplexMap (toSSet.map f) (ModuleCat.of R R)).f n).hom 1 = _
  rw [SSet.ι_chainComplexMap_f]

/-- Naturality on constant simplices, for every diagonal approximation: `τ` on the constant
`n`-simplex at `x` is `(c_x ⊗ c_x)_*` of `τ` on the point's constant `n`-simplex, where
`c_x : pt → X` is the map at `x`. -/
theorem diagonalApproximation_app_constSimplex (τ : DiagonalApproximation R) (X : TopCat.{u})
    (x : X) (n : ℕ) :
    ((τ.app X).f n).hom (simplexChain R (constSimplex x n)) =
      ((HomologicalComplex.tensorHom ((singularChainComplex R).map (constMap x))
        ((singularChainComplex R).map (constMap x))).f n).hom
        (((τ.app pt).f n).hom (simplexChain R (constSimplex (X := pt) PUnit.unit n))) := by
  rw [← toSSet_map_constSimplex, ← map_simplexChain]
  exact congrArg (fun φ => (φ.f n).hom (simplexChain R (constSimplex (X := pt) PUnit.unit n)))
    (τ.naturality (constMap x))

/-- Evaluating against the augmentation cochain `ε ∈ S^q(X)` on a `q`-simplex returns the middle
factor, for every `(p, q)`: `E(ε ⊗ z ⊗ w) = z` (no Koszul sign `(-1)^{pq}`). -/
theorem partialEvaluation_aug (X : TopCat.{u}) (p q : ℕ) (z : ((singularChainComplex R).obj X).X p)
    (w : (toSSet.obj X) _⦋q⦌) :
    partialEvaluation R X X p q (((aug R X q).hom ⊗ₜ z) ⊗ₜ simplexChain R w) = z := by
  simp [partialEvaluation]
  exact (congrArg (fun c : R => c • z) (aug_simplexChain w)).trans (one_smul R z)

/-- Agreement with the Kronecker pairing: `ε(E(a ⊗ σ ⊗ w)) = ⟨a, w⟩` for a point `σ`. -/
theorem aug_partialEvaluation (X Y : TopCat.{u}) (q : ℕ)
    (a : ((singularChainComplex R).obj Y).X q →ₗ[R] R) (σ : (toSSet.obj X) _⦋0⦌)
    (w : ((singularChainComplex R).obj Y).X q) :
    (aug R X 0).hom (partialEvaluation R X Y 0 q ((a ⊗ₜ simplexChain R σ) ⊗ₜ w)) = a w := by
  simp [partialEvaluation]
  exact (congrArg (fun c : R => a w * c) (aug_simplexChain σ)).trans (mul_one _)

/-- The slant product of a point: `a \ (σ, τ) = a(τ) σ` in `S_0(X)`. -/
theorem slantProduct_prodSimplex (A : ProdToTensorChainMap R) {X Y : TopCat.{u}}
    (a : ((singularChainComplex R).obj Y).X 0 →ₗ[R] R) (σ : (toSSet.obj X) _⦋0⦌)
    (τ : (toSSet.obj Y) _⦋0⦌) :
    slantProduct R A 0 a (simplexChain R (prodSimplex σ τ)) =
      a (simplexChain R τ) • simplexChain R σ := by
  rw [slantProduct, LinearMap.comp_apply]
  erw [A.app_zero X Y σ τ]
  rw [mapBifunctorDesc_ιTensorObj_apply, dif_pos rfl]
  rfl

/-- Non-instance: over a nontrivial ring the zero family is not an Eilenberg–Zilber map
`S_*(X × Y) → S_*X ⊗ S_*Y`. -/
theorem ProdToTensorChainMap.app_pt_ne_zero [Nontrivial R] (A : ProdToTensorChainMap R) :
    A.app pt pt ≠ 0 := by
  intro h
  have e := A.app_zero pt pt ptSimplex ptSimplex
  rw [h] at e
  have e' := congrArg (fun t => (aug R pt 0).hom ((contract R pt).hom t)) e
  simp only [HomologicalComplex.zero_f, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero] at e'
  exact zero_ne_one (e'.trans ((congrArg (aug R pt 0).hom (contract_ιTensorObj ptSimplex)).trans
    (aug_simplexChain _)))

end TopCat.CrossProductSanity

namespace TopCat.CrossProductSanity.AW

open MonoidalCategory Opposite

/-- The order-preserving map `⦋m⦌ ⟶ ⦋k⦌`, `i ↦ min (f i) k`, of a monotone `f : ℕ → ℕ`. -/
def gop (m k : ℕ) (f : ℕ → ℕ) (hf : Monotone f) : ⦋m⦌ ⟶ ⦋k⦌ :=
  SimplexCategory.mkHom ⟨fun i => ⟨min (f i) k, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
    fun _ _ h => Fin.mk_le_mk.2 (min_le_min_right _ (hf (Fin.le_iff_val_le_val.1 h)))⟩

theorem gop_apply (m k : ℕ) (f : ℕ → ℕ) (hf : Monotone f) (i : Fin (m + 1)) :
    ((gop m k f hf).toOrderHom i : ℕ) = min (f i) k := rfl

theorem gop_ext {m k : ℕ} {f g : ℕ → ℕ} (hf : Monotone f) (hg : Monotone g)
    (h : ∀ i ≤ m, min (f i) k = min (g i) k) : gop m k f hf = gop m k g hg := by
  ext i
  exact h i (Nat.le_of_lt_succ i.isLt)

theorem gop_comp {m k l : ℕ} {f g : ℕ → ℕ} (hf : Monotone f) (hg : Monotone g) :
    gop m k f hf ≫ gop k l g hg =
      gop m l (fun x => g (min (f x) k)) (fun _ _ h => hg (min_le_min_right _ (hf h))) := rfl

theorem gop_id (m : ℕ) : gop m m (fun x => x) monotone_id = 𝟙 _ := by
  ext i
  exact Nat.min_eq_left (Nat.le_of_lt_succ i.isLt)

theorem skip_mono (i : ℕ) : Monotone fun x : ℕ => if x < i then x else x + 1 := by
  intro a b h
  dsimp only
  split_ifs <;> omega

theorem shift_mono (c : ℕ) : Monotone fun x : ℕ => x + c := fun _ _ h => Nat.add_le_add_right h c

theorem δ_eq_gop {n : ℕ} (i : Fin (n + 2)) :
    SimplexCategory.δ i = gop n (n + 1) (fun x => if x < i then x else x + 1) (skip_mono i) := by
  ext j
  rw [gop_apply]
  simp only [SimplexCategory.δ, SimplexCategory.mkHom, SimplexCategory.Hom.toOrderHom_mk,
    OrderEmbedding.toOrderHom_coe, Fin.succAboveOrderEmb_apply, Fin.succAbove]
  split_ifs with h1 h2 h2 <;> simp [Fin.lt_def] at * <;> omega

variable (R : Type u) [CommRing R]

/-- The elementary tensor `a ⊗ b` placed in degree `n` of `C_*K ⊗ C_*L` (zero unless
`deg a + deg b = n`). -/
def T {K L : SSet.{u}} (n : ℕ) {p q : ℕ} (a : K _⦋p⦌) (b : L _⦋q⦌) :
    ModuleCat.of R R ⟶ (HomologicalComplex.tensorObj (K.chainComplex (ModuleCat.of R R))
      (L.chainComplex (ModuleCat.of R R))).X n :=
  (λ_ (ModuleCat.of R R)).inv ≫ (K.ιChainComplex a ⊗ₘ L.ιChainComplex b) ≫
    HomologicalComplex.ιMapBifunctorOrZero (K.chainComplex (ModuleCat.of R R))
      (L.chainComplex (ModuleCat.of R R)) (curriedTensor _) (ComplexShape.down ℕ) p q n

variable {R}

theorem T_eq_zero {K L : SSet.{u}} (n : ℕ) {p q : ℕ} (a : K _⦋p⦌) (b : L _⦋q⦌) (h : p + q ≠ n) :
    T R n a b = 0 := by
  rw [T, HomologicalComplex.ιMapBifunctorOrZero_eq_zero _ _ _ _ _ _ _ h, comp_zero, comp_zero]

/-- `(∑ cᵢ • fᵢ) ⊗ g = ∑ cᵢ • (fᵢ ⊗ g)`. -/
theorem zsmul_sum_tensor {A B P Q : ModuleCat.{u} R} {ι : Type} (s : Finset ι) (c : ι → ℤ)
    (f : ι → (A ⟶ B)) (g : P ⟶ Q) :
    (∑ i ∈ s, c i • f i) ⊗ₘ g = ∑ i ∈ s, c i • (f i ⊗ₘ g) := by
  rw [sum_tensor]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tensorHom_def, tensorHom_def, ← Preadditive.zsmul_comp]
  congr 1
  exact ((tensoringRight (ModuleCat.{u} R)).obj P).map_zsmul

theorem tensor_zsmul_sum {A B P Q : ModuleCat.{u} R} {ι : Type} (s : Finset ι) (c : ι → ℤ)
    (f : ι → (A ⟶ B)) (g : P ⟶ Q) :
    g ⊗ₘ (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • (g ⊗ₘ f i) := by
  rw [tensor_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tensorHom_def', tensorHom_def', ← Preadditive.zsmul_comp]
  congr 1
  exact ((tensoringLeft (ModuleCat.{u} R)).obj P).map_zsmul

/-- The differential of a chain complex of a simplicial set on an elementary chain, with the
faces written as `gop`. -/
theorem ι_d_gop (K : SSet.{u}) {p : ℕ} (a : K _⦋p + 1⦌) :
    K.ιChainComplex (R := ModuleCat.of R R) a ≫ (K.chainComplex (ModuleCat.of R R)).d (p + 1) p =
      ∑ i ∈ Finset.range (p + 2), ((-1 : ℤ) ^ i) •
        K.ιChainComplex (R := ModuleCat.of R R) (K.map (gop p (p + 1) _ (skip_mono i)).op a) := by
  rw [SSet.ιChainComplex_d, ← Fin.sum_univ_eq_sum_range
    (fun i => ((-1 : ℤ) ^ i) •
      K.ιChainComplex (R := ModuleCat.of R R) (K.map (gop p (p + 1) _ (skip_mono i)).op a))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [SimplicialObject.δ, δ_eq_gop]

theorem T_D {K L : SSet.{u}} (k : ℕ) {p q : ℕ} (a : K _⦋p⦌) (b : L _⦋q⦌) (h : p + q = k + 1) :
    T R (k + 1) a b ≫ (HomologicalComplex.tensorObj (K.chainComplex (ModuleCat.of R R))
      (L.chainComplex (ModuleCat.of R R))).d (k + 1) k =
    ∑ i ∈ Finset.range (p + 1), ((-1 : ℤ) ^ i) •
        T R k (K.map (gop (p - 1) p _ (skip_mono i)).op a) b +
      ((-1 : ℤ) ^ p) • ∑ j ∈ Finset.range (q + 1), ((-1 : ℤ) ^ j) •
        T R k a (L.map (gop (q - 1) q _ (skip_mono j)).op b) := by
  rw [T, HomologicalComplex.ιMapBifunctorOrZero_eq (K.chainComplex (ModuleCat.of R R))
    (L.chainComplex (ModuleCat.of R R)) _ _ _ _ _ h,
    HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add]
  simp only [Category.assoc, HomologicalComplex.mapBifunctor.ι_D₁,
    HomologicalComplex.mapBifunctor.ι_D₂]
  congr 1
  · rcases p with _ | p
    · rw [HomologicalComplex.mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ (by simp), comp_zero, comp_zero,
        Finset.sum_range_one, T_eq_zero _ _ _ (by omega), smul_zero]
    · rw [HomologicalComplex.mapBifunctor.d₁_eq' _ _ _ _ (show (ComplexShape.down ℕ).Rel (p + 1) p
        from rfl)]
      have e : ComplexShape.ε₁ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
        (p + 1, q) = 1 := rfl
      rw [e, one_smul, curriedTensor_map_app, ← tensorHom_id, ← Category.assoc (_ ⊗ₘ _),
        tensorHom_comp_tensorHom, Category.comp_id, ι_d_gop, zsmul_sum_tensor,
        Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
      rfl
  · rcases q with _ | q
    · rw [HomologicalComplex.mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ (by simp), comp_zero, comp_zero,
        Finset.sum_range_one, T_eq_zero _ _ _ (by omega), smul_zero, smul_zero]
    · rw [HomologicalComplex.mapBifunctor.d₂_eq' _ _ _ _ _ (show (ComplexShape.down ℕ).Rel (q + 1) q
        from rfl)]
      have e : ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)
        (p, q + 1) = (-1 : ℤˣ) ^ p := rfl
      rw [e, Units.smul_def, Preadditive.comp_zsmul, Preadditive.comp_zsmul]
      simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
      congr 1
      rw [curriedTensor_obj_map, ← id_tensorHom, ← Category.assoc (_ ⊗ₘ _),
        tensorHom_comp_tensorHom]
      erw [Category.comp_id]
      rw [ι_d_gop, tensor_zsmul_sum,
        Preadditive.sum_comp, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
      rfl

/-- The cancellation pattern behind the Alexander–Whitney chain-map identity, over any abelian
group: the last face of a front piece cancels the first face of the following back piece. -/
theorem telescope {M : Type*} [AddCommGroup M] (n : ℕ) (A B C : ℕ → ℕ → M) (hA0 : A 0 0 = 0)
    (hB : ∀ j, B (n + 1) j = 0) (hlast : ∀ p ≤ n, A (p + 1) (p + 1) = B p 0)
    (h1 : ∀ p ≤ n, ∀ i ≤ p, A (p + 1) i = C p i)
    (h2 : ∀ p ≤ n, ∀ j < n + 1 - p, B p (j + 1) = C p (p + 1 + j)) :
    ∑ p ∈ Finset.range (n + 1 + 1), (∑ i ∈ Finset.range (p + 1), ((-1 : ℤ) ^ i) • A p i +
      ((-1 : ℤ) ^ p) • ∑ j ∈ Finset.range (n + 1 - p + 1), ((-1 : ℤ) ^ j) • B p j) =
    ∑ p ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1 + 1), ((-1 : ℤ) ^ i) • C p i := by
  have eA : ∑ p ∈ Finset.range (n + 1 + 1), ∑ i ∈ Finset.range (p + 1), ((-1 : ℤ) ^ i) • A p i =
      ∑ p ∈ Finset.range (n + 1), (∑ i ∈ Finset.range (p + 1), ((-1 : ℤ) ^ i) • A (p + 1) i +
        ((-1 : ℤ) ^ (p + 1)) • A (p + 1) (p + 1)) := by
    rw [Finset.sum_range_succ']
    simp only [zero_add, Finset.sum_range_one, pow_zero, hA0, smul_zero, add_zero]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_range_succ _ _
  have eB : ∑ p ∈ Finset.range (n + 1 + 1), ((-1 : ℤ) ^ p) •
        ∑ j ∈ Finset.range (n + 1 - p + 1), ((-1 : ℤ) ^ j) • B p j =
      ∑ p ∈ Finset.range (n + 1), ((-1 : ℤ) ^ p) •
        (∑ j ∈ Finset.range (n + 1 - p), ((-1 : ℤ) ^ (j + 1)) • B p (j + 1) + B p 0) := by
    rw [Finset.sum_range_succ]
    simp only [hB, smul_zero, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_range_succ', pow_zero, one_smul]
  have eC : ∀ p ∈ Finset.range (n + 1),
      ∑ i ∈ Finset.range (n + 1 + 1), ((-1 : ℤ) ^ i) • C p i =
        ∑ i ∈ Finset.range (p + 1), ((-1 : ℤ) ^ i) • C p i +
          ∑ j ∈ Finset.range (n + 1 - p), ((-1 : ℤ) ^ (p + 1 + j)) • C p (p + 1 + j) := by
    intro p hp
    rw [Finset.mem_range] at hp
    rw [show n + 1 + 1 = (p + 1) + (n + 1 - p) by omega, Finset.sum_range_add]
  rw [Finset.sum_add_distrib, eA, eB, ← Finset.sum_add_distrib, Finset.sum_congr rfl eC]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_range] at hp
  have s1 : ∑ i ∈ Finset.range (p + 1), ((-1 : ℤ) ^ i) • A (p + 1) i =
      ∑ i ∈ Finset.range (p + 1), ((-1 : ℤ) ^ i) • C p i :=
    Finset.sum_congr rfl fun i hi => by rw [h1 p (by omega) i (by simp at hi; omega)]
  have s2 : ∑ j ∈ Finset.range (n + 1 - p), ((-1 : ℤ) ^ (j + 1)) • B p (j + 1) =
      ∑ j ∈ Finset.range (n + 1 - p), ((-1 : ℤ) ^ (j + 1)) • C p (p + 1 + j) :=
    Finset.sum_congr rfl fun j hj => by rw [h2 p (by omega) j (by simpa using hj)]
  rw [s1, s2, hlast p (by omega), smul_add, Finset.smul_sum]
  have e : ∑ j ∈ Finset.range (n + 1 - p), ((-1 : ℤ) ^ p) • ((-1 : ℤ) ^ (j + 1)) • C p (p + 1 + j) =
      ∑ j ∈ Finset.range (n + 1 - p), ((-1 : ℤ) ^ (p + 1 + j)) • C p (p + 1 + j) :=
    Finset.sum_congr rfl fun j _ => by rw [smul_smul, ← pow_add, add_assoc, add_comm 1 j]
  rw [e, pow_succ]
  module

/-- The front `p`-face `⦋p⦌ ⟶ ⦋n⦌`, `i ↦ i`. -/
def front (p n : ℕ) : ⦋p⦌ ⟶ ⦋n⦌ := gop p n (fun x => x) monotone_id

/-- The back `q`-face `⦋q⦌ ⟶ ⦋n⦌`, `j ↦ j + (n - q)`. -/
def back (q n : ℕ) : ⦋q⦌ ⟶ ⦋n⦌ := gop q n (fun x => x + (n - q)) (shift_mono _)

theorem map_map_gop (K : SSet.{u}) {a b c : ℕ} {f g : ℕ → ℕ} (hf : Monotone f) (hg : Monotone g)
    (s : K _⦋c⦌) : K.map (gop a b g hg).op (K.map (gop b c f hf).op s) =
      K.map (gop a c (fun x => f (min (g x) b)) (fun _ _ h => hf (min_le_min_right _ (hg h)))).op
        s := by
  rw [← gop_comp, op_comp, Functor.map_comp_apply]

theorem T_congr {K L : SSet.{u}} (n N : ℕ) (s : K _⦋N⦌) (t : L _⦋N⦌) {p p' q q' : ℕ}
    {f f' g g' : ℕ → ℕ} (hf : Monotone f) (hf' : Monotone f') (hg : Monotone g)
    (hg' : Monotone g') (hp : p = p') (hq : q = q') (ef : ∀ i ≤ p, min (f i) N = min (f' i) N)
    (eg : ∀ j ≤ q, min (g j) N = min (g' j) N) :
    T R n (K.map (gop p N f hf).op s) (L.map (gop q N g hg).op t) =
      T R n (K.map (gop p' N f' hf').op s) (L.map (gop q' N g' hg').op t) := by
  subst hp hq
  rw [gop_ext hf hf' ef, gop_ext hg hg' eg]

variable (R) in
/-- The Alexander–Whitney sum `∑_{p + q = n} s⌊0..p⌋ ⊗ t⌊p..n⌋` of two `n`-simplices. -/
def awF {K L : SSet.{u}} (n : ℕ) (s : K _⦋n⦌) (t : L _⦋n⦌) :
    ModuleCat.of R R ⟶ (HomologicalComplex.tensorObj (K.chainComplex (ModuleCat.of R R))
      (L.chainComplex (ModuleCat.of R R))).X n :=
  ∑ p ∈ Finset.range (n + 1), T R n (K.map (front p n).op s) (L.map (back (n - p) n).op t)

/-- The Alexander–Whitney identity `d ∘ AW = AW ∘ d` on a pair of `(n + 1)`-simplices. -/
theorem awF_D {K L : SSet.{u}} (n : ℕ) (s : K _⦋n + 1⦌) (t : L _⦋n + 1⦌) :
    awF R (n + 1) s t ≫ (HomologicalComplex.tensorObj (K.chainComplex (ModuleCat.of R R))
      (L.chainComplex (ModuleCat.of R R))).d (n + 1) n =
    ∑ i ∈ Finset.range (n + 1 + 1), ((-1 : ℤ) ^ i) • awF R n
      (K.map (gop n (n + 1) _ (skip_mono i)).op s)
      (L.map (gop n (n + 1) _ (skip_mono i)).op t) := by
  simp only [awF, Finset.smul_sum, Preadditive.sum_comp]
  rw [Finset.sum_congr rfl fun p hp => T_D n _ _ (by simp at hp; omega)]
  conv_rhs => rw [Finset.sum_comm]
  simp only [front, back, map_map_gop]
  refine telescope n _ _ _ ?_ ?_ ?_ ?_ ?_
  · exact T_eq_zero _ _ _ (by omega)
  · exact fun j => T_eq_zero _ _ _ (by omega)
  · intro p hp
    exact T_congr _ _ _ _ _ _ _ _ (by omega) (by omega)
      (fun i hi => by split_ifs <;> omega) (fun i hi => by split_ifs <;> omega)
  · intro p hp i hi
    exact T_congr _ _ _ _ _ _ _ _ (by omega) (by omega)
      (fun x hx => by split_ifs <;> omega) (fun x hx => by split_ifs <;> omega)
  · intro p hp j hj
    exact T_congr _ _ _ _ _ _ _ _ (by omega) (by omega)
      (fun x hx => by split_ifs <;> omega) (fun x hx => by split_ifs <;> omega)

variable (R) in
/-- The Alexander–Whitney map in degree `n`, on the summand of each `n`-simplex of `M`. -/
def awDesc {M K L : SSet.{u}} (f₁ : M ⟶ K) (f₂ : M ⟶ L) (n : ℕ) :
    (M.chainComplex (ModuleCat.of R R)).X n ⟶ (HomologicalComplex.tensorObj
      (K.chainComplex (ModuleCat.of R R)) (L.chainComplex (ModuleCat.of R R))).X n :=
  Sigma.desc fun σ : M _⦋n⦌ => awF R n (f₁.app _ σ) (f₂.app _ σ)

theorem ι_awDesc {M K L : SSet.{u}} (f₁ : M ⟶ K) (f₂ : M ⟶ L) {n : ℕ} (σ : M _⦋n⦌) :
    M.ιChainComplex (R := ModuleCat.of R R) σ ≫ awDesc R f₁ f₂ n =
      awF R n (f₁.app _ σ) (f₂.app _ σ) :=
  Sigma.ι_desc _ σ

variable (R) in
/-- The Alexander–Whitney chain map `C_*M → C_*K ⊗ C_*L` along two maps `M ⟶ K`, `M ⟶ L`,
`σ ↦ ∑_{p + q = n} f₁(σ)⌊0..p⌋ ⊗ f₂(σ)⌊p..n⌋`. -/
def awHom {M K L : SSet.{u}} (f₁ : M ⟶ K) (f₂ : M ⟶ L) :
    M.chainComplex (ModuleCat.of R R) ⟶ HomologicalComplex.tensorObj
      (K.chainComplex (ModuleCat.of R R)) (L.chainComplex (ModuleCat.of R R)) where
  f n := awDesc R f₁ f₂ n
  comm' := by
    rintro i n (rfl : n + 1 = i)
    refine SSet.chainComplex_hom_ext fun σ => ?_
    rw [← Category.assoc, ι_awDesc, awF_D, ← Category.assoc, ι_d_gop, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.zsmul_comp, ι_awDesc, NatTrans.naturality_apply, NatTrans.naturality_apply]

theorem ι_awHom_f {M K L : SSet.{u}} (f₁ : M ⟶ K) (f₂ : M ⟶ L) {n : ℕ} (σ : M _⦋n⦌) :
    M.ιChainComplex (R := ModuleCat.of R R) σ ≫ (awHom R f₁ f₂).f n =
      awF R n (f₁.app _ σ) (f₂.app _ σ) :=
  ι_awDesc _ _ σ

theorem T_map {K K' L L' : SSet.{u}} (φ : K ⟶ K') (ψ : L ⟶ L') (n : ℕ) {p q : ℕ} (a : K _⦋p⦌)
    (b : L _⦋q⦌) :
    T R n a b ≫ (HomologicalComplex.tensorHom (SSet.chainComplexMap φ (ModuleCat.of R R))
      (SSet.chainComplexMap ψ (ModuleCat.of R R))).f n = T R n (φ.app _ a) (ψ.app _ b) := by
  by_cases h : p + q = n
  · rw [T, T, HomologicalComplex.ιMapBifunctorOrZero_eq (K.chainComplex (ModuleCat.of R R))
      (L.chainComplex (ModuleCat.of R R)) _ _ _ _ _ h,
      HomologicalComplex.ιMapBifunctorOrZero_eq (K'.chainComplex (ModuleCat.of R R))
      (L'.chainComplex (ModuleCat.of R R)) _ _ _ _ _ h, Category.assoc, Category.assoc,
      HomologicalComplex.ι_mapBifunctorMap, curriedTensor_map_app, curriedTensor_obj_map,
      ← tensorHom_id, ← id_tensorHom]
    simp only [← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id,
      SSet.ι_chainComplexMap_f]
    erw [SSet.ι_chainComplexMap_f]
  · rw [T_eq_zero _ _ _ h, T_eq_zero _ _ _ h, zero_comp]

theorem awHom_naturality {M M' K K' L L' : SSet.{u}} (f₁ : M ⟶ K) (f₂ : M ⟶ L) (f₁' : M' ⟶ K')
    (f₂' : M' ⟶ L') (h : M ⟶ M') (φ : K ⟶ K') (ψ : L ⟶ L')
    (h₁ : ∀ n (σ : M _⦋n⦌), φ.app _ (f₁.app _ σ) = f₁'.app _ (h.app _ σ))
    (h₂ : ∀ n (σ : M _⦋n⦌), ψ.app _ (f₂.app _ σ) = f₂'.app _ (h.app _ σ)) :
    SSet.chainComplexMap h (ModuleCat.of R R) ≫ awHom R f₁' f₂' =
      awHom R f₁ f₂ ≫ HomologicalComplex.tensorHom (SSet.chainComplexMap φ (ModuleCat.of R R))
        (SSet.chainComplexMap ψ (ModuleCat.of R R)) := by
  ext n : 1
  refine SSet.chainComplex_hom_ext fun σ => ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ← Category.assoc,
    SSet.ι_chainComplexMap_f, ι_awHom_f, ← Category.assoc, ι_awHom_f, awF, awF,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [T_map, NatTrans.naturality_apply, NatTrans.naturality_apply, h₁, h₂]

theorem awF_zero {K L : SSet.{u}} (s : K _⦋0⦌) (t : L _⦋0⦌) : awF R 0 s t = T R 0 s t := by
  rw [awF, Finset.sum_range_one, show front 0 0 = 𝟙 _ from gop_id 0,
    show back (0 - 0) 0 = 𝟙 _ from gop_id 0]
  simp only [op_id, Functor.map_id_apply]

theorem T_zero_apply {K L : SSet.{u}} (s : K _⦋0⦌) (t : L _⦋0⦌) :
    (T R 0 s t).hom 1 = (HomologicalComplex.ιTensorObj (K.chainComplex (ModuleCat.of R R))
      (L.chainComplex (ModuleCat.of R R)) 0 0 0 rfl).hom
        ((K.ιChainComplex (R := ModuleCat.of R R) s).hom 1 ⊗ₜ
          (L.ιChainComplex (R := ModuleCat.of R R) t).hom 1) := by
  rw [T, HomologicalComplex.ιMapBifunctorOrZero_eq (K.chainComplex (ModuleCat.of R R))
    (L.chainComplex (ModuleCat.of R R)) _ _ 0 0 0 rfl]
  rfl

/-- The projections of a product of spaces. -/
def prl (X Y : TopCat.{u}) : TopCat.of (X × Y) ⟶ X := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

/-- The projections of a product of spaces. -/
def prr (X Y : TopCat.{u}) : TopCat.of (X × Y) ⟶ Y := TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

variable (R) in
/-- The Alexander–Whitney map `A : S_*(X × Y) → S_*X ⊗ S_*Y`,
`A(σ) = ∑_{p + q = n} (pr₁ σ)⌊0..p⌋ ⊗ (pr₂ σ)⌊p..n⌋`, over any commutative ring `R`. -/
def alexanderWhitney : TopCat.ProdToTensorChainMap R where
  app X Y := awHom R (TopCat.toSSet.map (prl X Y)) (TopCat.toSSet.map (prr X Y))
  naturality {X X' Y Y'} f g := awHom_naturality _ _ _ _
    (TopCat.toSSet.map (TopCat.ofHom (f.hom.prodMap g.hom))) (TopCat.toSSet.map f)
    (TopCat.toSSet.map g) (fun _ _ => rfl) (fun _ _ => rfl)
  app_zero X Y σ τ := by
    change ((TopCat.toSSet.obj (TopCat.of (X × Y))).ιChainComplex (TopCat.prodSimplex σ τ) ≫
      (awHom R (TopCat.toSSet.map (prl X Y)) (TopCat.toSSet.map (prr X Y))).f 0).hom 1 = _
    rw [ι_awHom_f, awF_zero, T_zero_apply]
    rfl

/-- The diagonal `X → X × X`. -/
def diag (X : TopCat.{u}) : X ⟶ TopCat.of (X × X) :=
  TopCat.ofHom ⟨fun x => (x, x), continuous_id.prodMk continuous_id⟩

variable (R) in
/-- The Alexander–Whitney diagonal approximation `τ = A ∘ Δ_*`,
`τ(σ) = ∑_{p + q = n} σ⌊0..p⌋ ⊗ σ⌊p..n⌋`, over any commutative ring `R`. -/
def awDiagonal : TopCat.DiagonalApproximation R where
  app X := (TopCat.singularChainComplex R).map (diag X) ≫ (alexanderWhitney R).app X X
  naturality {X Y} f := by
    rw [← Category.assoc, ← Functor.map_comp,
      show f ≫ diag Y = diag X ≫ TopCat.ofHom (f.hom.prodMap f.hom) from rfl, Functor.map_comp,
      Category.assoc, (alexanderWhitney R).naturality, Category.assoc]
  app_zero X σ := by
    change (((TopCat.toSSet.obj X).ιChainComplex σ ≫
      (SSet.chainComplexMap (TopCat.toSSet.map (diag X)) (ModuleCat.of R R)).f 0) ≫
      (awHom R (TopCat.toSSet.map (prl X X)) (TopCat.toSSet.map (prr X X))).f 0).hom 1 = _
    rw [SSet.ι_chainComplexMap_f, ι_awHom_f, awF_zero, T_zero_apply]
    rfl

end TopCat.CrossProductSanity.AW

namespace TopCat.CrossProductSanity

/-- The Alexander–Whitney map `S_*(X × Y; ℤ) → S_*(X; ℤ) ⊗ S_*(Y; ℤ)`: a genuine
Eilenberg–Zilber map `A` with integer coefficients. -/
def alexanderWhitneyZ : TopCat.ProdToTensorChainMap.{0} ℤ := AW.alexanderWhitney ℤ

/-- The Alexander–Whitney diagonal approximation `S_*(X; ℤ) → S_*(X; ℤ) ⊗ S_*(X; ℤ)`,
`σ ↦ ∑_{p + q = n} σ⌊0..p⌋ ⊗ σ⌊p..n⌋`, with integer coefficients. -/
def awDiagonalZ : TopCat.DiagonalApproximation.{0} ℤ := AW.awDiagonal ℤ

/-- Degenerate: over the zero ring every chain module is `0`, so the zero family is an
Eilenberg–Zilber map `S_*X ⊗ S_*Y → S_*(X × Y)`. -/
def tensorToProdZeroRing : TopCat.TensorToProdChainMap.{0} PUnit.{1} where
  app _ _ := 0
  naturality _ _ := by rw [comp_zero, zero_comp]
  app_zero _ _ _ _ := Subsingleton.elim (h := Module.subsingleton PUnit.{1} _) _ _

variable {R : Type u} [CommRing R]

/-- The elementary tensor `a ⊗ b` placed in degree `n` is `ι_{p,q}(a ⊗ b)` when `p + q = n`. -/
theorem T_apply {K L : SSet.{u}} {n p q : ℕ} (a : K _⦋p⦌) (b : L _⦋q⦌) (h : p + q = n) :
    (AW.T R n a b).hom 1 = (HomologicalComplex.ιTensorObj (K.chainComplex (ModuleCat.of R R))
      (L.chainComplex (ModuleCat.of R R)) p q n h).hom
        ((K.ιChainComplex (R := ModuleCat.of R R) a).hom 1 ⊗ₜ
          (L.ιChainComplex (R := ModuleCat.of R R) b).hom 1) := by
  rw [AW.T, HomologicalComplex.ιMapBifunctorOrZero_eq (K.chainComplex (ModuleCat.of R R))
    (L.chainComplex (ModuleCat.of R R)) _ _ _ _ _ h]
  rfl

/-- The Alexander–Whitney map on an elementary chain is the Alexander–Whitney sum. -/
theorem alexanderWhitney_app_f_apply (X Y : TopCat.{u}) {n : ℕ}
    (σ : (toSSet.obj (TopCat.of (X × Y))) _⦋n⦌) :
    (((AW.alexanderWhitney R).app X Y).f n).hom (simplexChain R σ) =
      (AW.awF R n ((toSSet.map (AW.prl X Y)).app _ σ)
        ((toSSet.map (AW.prr X Y)).app _ σ)).hom 1 := by
  change ((toSSet.obj _).ιChainComplex σ ≫
    (AW.awHom R (toSSet.map (AW.prl X Y)) (toSSet.map (AW.prr X Y))).f n).hom 1 = _
  rw [AW.ι_awHom_f]

variable (R) in
/-- The slant product in bidegree `(1, 1)`, with no sign: on the point, for the Alexander–Whitney
map, `ε \ (c₂, c₂) = c₁`, where `c_n` is the constant `n`-simplex and `ε` the augmentation
`1`-cochain. The summand `(1, 1)` of `A(c₂, c₂)` is `c₁ ⊗ c₁`, and `ε(c₁) = 1`; a sign
`(-1)^{pq}` would give `-c₁`. -/
theorem slantProduct_alexanderWhitney_one_one :
    slantProduct R (AW.alexanderWhitney R) 1 (aug R pt 1).hom
        (simplexChain R (prodSimplex (constSimplex (X := pt) PUnit.unit 2)
          (constSimplex (X := pt) PUnit.unit 2))) =
      simplexChain R (constSimplex (X := pt) PUnit.unit 1) := by
  rw [slantProduct, LinearMap.comp_apply, alexanderWhitney_app_f_apply, AW.awF]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ModuleCat.hom_add,
    LinearMap.add_apply]
  rw [T_apply, T_apply, T_apply]
  erw [map_add, map_add]
  erw [mapBifunctorDesc_ιTensorObj_apply, mapBifunctorDesc_ιTensorObj_apply,
    mapBifunctorDesc_ιTensorObj_apply]
  rw [dif_neg (by decide), dif_pos rfl, dif_neg (by decide)]
  change (0 : ((singularChainComplex R).obj pt).X 1) + partialEvaluation R pt pt 1 1
    (((aug R pt 1).hom ⊗ₜ simplexChain R (constSimplex (X := pt) PUnit.unit 1)) ⊗ₜ
      simplexChain R (constSimplex (X := pt) PUnit.unit 1)) + 0 = _
  rw [zero_add, add_zero, partialEvaluation_aug]
  all_goals rfl

end TopCat.CrossProductSanity

namespace TopCat.CrossProductSanity.AW.ShufflePrep

open MonoidalCategory Opposite

variable {R : Type u} [CommRing R]

section ShuffleCore

open Finset

namespace EZ

/-- The level `#{x ∈ S | x < k}` of the vertex `k` of the lattice path with horizontal steps `S`. -/
def lv (S : Finset ℕ) (k : ℕ) : ℕ := (S.filter (· < k)).card

/-- `x ↦ x` below `i`, `x ↦ x + 1` from `i` on. -/
def skp (i x : ℕ) : ℕ := if x < i then x else x + 1

/-- `x ↦ x` below `r`, `x ↦ x - 1` from `r` on. -/
def unskp (r x : ℕ) : ℕ := if x < r then x else x - 1

/-- The sign of the `(p, q)`-shuffle with horizontal steps `S`. -/
def sgn (p : ℕ) (S : Finset ℕ) : ℤ := (-1) ^ (∑ x ∈ S, x + ∑ m ∈ range p, m)

theorem negpow {a b : ℕ} (h : a % 2 = b % 2) : (-1 : ℤ) ^ a = (-1) ^ b := by
  rw [neg_one_pow_eq_pow_mod_two, h, ← neg_one_pow_eq_pow_mod_two]

theorem lv_succ (S : Finset ℕ) (k : ℕ) : lv S (k + 1) = lv S k + if k ∈ S then 1 else 0 := by
  unfold lv
  have e : S.filter (· < k + 1) = S.filter (· < k) ∪ S.filter (· = k) := by
    ext x; by_cases hx : x ∈ S <;> simp [hx] <;> omega
  rw [e, card_union_of_disjoint (disjoint_filter.2 fun x _ h1 h2 => by omega), filter_eq' S k]
  split_ifs <;> simp

theorem lv_mono (S : Finset ℕ) : Monotone (lv S) := fun a b h =>
  card_le_card fun x hx => by simp only [mem_filter] at hx ⊢; exact ⟨hx.1, by omega⟩

theorem lv_le_add (S : Finset ℕ) {x y : ℕ} (h : x ≤ y) : lv S y ≤ lv S x + (y - x) := by
  induction y, h using Nat.le_induction with
  | base => simp
  | succ y hy ih => rw [lv_succ]; split_ifs <;> omega

theorem lv_le (S : Finset ℕ) (k : ℕ) : lv S k ≤ k := by
  have h0 : lv S 0 = 0 := by simp [lv]
  have := lv_le_add S (Nat.zero_le k); omega

theorem lv_le_card (S : Finset ℕ) (k : ℕ) : lv S k ≤ S.card := card_le_card (filter_subset _ _)

theorem lv_of_subset {S : Finset ℕ} {n k : ℕ} (h : S ⊆ range n) (hk : n ≤ k) : lv S k = S.card := by
  unfold lv; congr 1; ext x; simp only [mem_filter, and_iff_left_iff_imp]
  intro hx; have := mem_range.1 (h hx); omega

theorem lv_image_skp (S : Finset ℕ) (r y : ℕ) :
    lv (S.image (skp r)) y = lv S (if y ≤ r then y else y - 1) := by
  unfold lv
  rw [filter_image,
    card_image_of_injective _ (fun a b h => by unfold skp at h; split_ifs at h <;> omega)]
  congr 1
  exact filter_congr fun x _ => by simp only [skp]; split_ifs <;> omega

theorem skp_ne (r x : ℕ) : skp r x ≠ r := by unfold skp; split_ifs <;> omega

theorem lv_insert_image_skp (S : Finset ℕ) (r y : ℕ) :
    lv (insert r (S.image (skp r))) y =
      lv S (if y ≤ r then y else y - 1) + if r < y then 1 else 0 := by
  rw [← lv_image_skp]; unfold lv
  rw [filter_insert]; split_ifs with h
  · rw [card_insert_of_notMem]; simp [skp_ne]
  · rfl

/-- Rank: `k ↦ lv S k` enumerates `S` as `0, …, #S - 1`. -/
theorem sum_lv {G : Type*} [AddCommMonoid G] (S : Finset ℕ) (H : ℕ → G) :
    ∑ k ∈ S, H (lv S k) = ∑ j ∈ range S.card, H j := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert M T hM ih =>
    have hMT : M ∉ T := fun h => lt_irrefl _ (hM M h)
    rw [sum_insert hMT, card_insert_of_notMem hMT, sum_range_succ, add_comm]
    have e1 : lv (insert M T) M = T.card := by
      unfold lv; congr 1; ext x; simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨h | h, h'⟩ <;> [omega; exact h]
      · intro h; exact ⟨Or.inr h, hM x h⟩
    rw [e1, ← ih]; congr 1
    refine sum_congr rfl fun k hk => ?_
    congr 1; unfold lv; congr 1; ext x; simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨h | h, h'⟩
      · have := hM k hk; omega
      · exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨Or.inr h, h'⟩

theorem unskp_skp (r x : ℕ) : unskp r (skp r x) = x := by unfold unskp skp; split_ifs <;> omega

theorem skp_unskp {r x : ℕ} (h : x ≠ r) : skp r (unskp r x) = x := by
  unfold unskp skp; split_ifs <;> omega

theorem skp_injective (r : ℕ) : Function.Injective (skp r) := fun a b h => by
  rw [← unskp_skp r a, h, unskp_skp]

theorem image_unskp_image_skp (T : Finset ℕ) (r : ℕ) : (T.image (skp r)).image (unskp r) = T := by
  rw [image_image]; conv_rhs => rw [← image_id (s := T)]
  exact image_congr fun x _ => unskp_skp r x

theorem image_skp_image_unskp (S : Finset ℕ) (r : ℕ) :
    ((S.erase r).image (unskp r)).image (skp r) = S.erase r := by
  rw [image_image]; conv_rhs => rw [← image_id (s := S.erase r)]
  exact image_congr fun x hx => skp_unskp (ne_of_mem_erase hx)

theorem sum_skp (S : Finset ℕ) (r : ℕ) :
    ∑ y ∈ S, skp r y = ∑ y ∈ S, y + (S.card - lv S r) := by
  have e : ∀ y ∈ S, skp r y = y + if y < r then 0 else 1 := fun y _ => by
    unfold skp; split_ifs <;> rfl
  rw [sum_congr rfl e, sum_add_distrib]
  congr 1
  have h1 := card_filter_add_card_filter_not (s := S) (fun y => y < r)
  rw [sum_ite, sum_const_zero, sum_const, smul_eq_mul, mul_one, zero_add]
  unfold lv; omega

theorem lv_compl (S : Finset ℕ) {n : ℕ} : ∀ k ≤ n, lv (range n \ S) k + lv S k = k := by
  intro k hk
  induction k with
  | zero => simp [lv]
  | succ k ih =>
    rw [lv_succ, lv_succ]
    have := ih (by omega)
    have hm : k ∈ range n \ S ↔ k ∉ S := by
      simp only [mem_sdiff, mem_range]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
    by_cases h : k ∈ S
    · rw [if_pos h, if_neg (by rw [hm]; exact not_not.2 h)]; omega
    · rw [if_neg h, if_pos (hm.2 h)]; omega

theorem mem_image_swap (S : Finset ℕ) (a b y : ℕ) :
    y ∈ S.image (Equiv.swap a b) ↔ Equiv.swap a b y ∈ S := by
  constructor
  · rintro h
    obtain ⟨z, hz, rfl⟩ := mem_image.1 h
    rwa [Equiv.swap_apply_self]
  · intro h; exact mem_image.2 ⟨_, h, Equiv.swap_apply_self _ _ _⟩

theorem lv_image_swap (S : Finset ℕ) {i y : ℕ} (hi : 1 ≤ i) (hy : y ≠ i) :
    lv (S.image (Equiv.swap (i - 1) i)) y = lv S y := by
  unfold lv
  rw [filter_image, card_image_of_injective _ (Equiv.injective _)]
  congr 1
  exact filter_congr fun x _ => by rw [Equiv.swap_apply_def]; split_ifs <;> omega

theorem sum_image_swap (S : Finset ℕ) {a b : ℕ} (ha : a ∈ S) (hb : b ∉ S) :
    ∑ x ∈ S.image (Equiv.swap a b), x + a = ∑ x ∈ S, x + b := by
  rw [sum_image fun x _ y _ h => (Equiv.injective _) h]
  conv_lhs => rw [← insert_erase ha]
  conv_rhs => rw [← insert_erase ha]
  rw [sum_insert (notMem_erase a S), sum_insert (notMem_erase a S), Equiv.swap_apply_left,
    sum_congr rfl fun x hx => Equiv.swap_apply_of_ne_of_ne (ne_of_mem_erase hx)
      (by rintro rfl; exact hb (mem_of_mem_erase hx))]
  omega

/-- All faces of all `(p, q)`-shuffles of total degree `n + 1`. -/
def P (n p : ℕ) : Finset (Finset ℕ × ℕ) := (range (n + 1)).powersetCard p ×ˢ range (n + 2)

/-- A face at a corner of the lattice path. -/
def isC (n : ℕ) (x : Finset ℕ × ℕ) : Prop := 1 ≤ x.2 ∧ x.2 ≤ n ∧ (x.2 - 1 ∈ x.1 ↔ x.2 ∉ x.1)

/-- A face inside a horizontal run. -/
def isH (n : ℕ) (x : Finset ℕ × ℕ) : Prop := x.2 - 1 ∈ x.1 ∧ (x.2 = n + 1 ∨ x.2 ∈ x.1)

/-- A face inside a vertical run. -/
def isV (n : ℕ) (x : Finset ℕ × ℕ) : Prop := x.2 - 1 ∉ x.1 ∧ (x.2 = n + 1 ∨ x.2 ∉ x.1)

instance (n : ℕ) : DecidablePred (isC n) := fun _ => by unfold isC; infer_instance
instance (n : ℕ) : DecidablePred (isH n) := fun _ => by unfold isH; infer_instance
instance (n : ℕ) : DecidablePred (isV n) := fun _ => by unfold isV; infer_instance

section Core

variable {G : Type*} [AddCommGroup G]

/-- The term of face `i` of the shuffle `S` in the boundary of the shuffle sum. -/
def w (p : ℕ) (F : (ℕ → ℕ) → (ℕ → ℕ) → G) (x : Finset ℕ × ℕ) : G :=
  (sgn p x.1 * (-1) ^ x.2) •
    F (fun y => lv x.1 (skp x.2 y)) (fun y => skp x.2 y - lv x.1 (skp x.2 y))

/-- The first-factor face index of a horizontal face. -/
def jH (x : Finset ℕ × ℕ) : ℕ := if x.2 = 0 then 0 else lv x.1 (x.2 - 1) + 1

/-- The second-factor face index of a vertical face. -/
def jV (x : Finset ℕ × ℕ) : ℕ := if x.2 = 0 then 0 else (x.2 - 1) - lv x.1 (x.2 - 1) + 1

/-- The shuffle term of the face `jH x` of the first simplex. -/
def wH (p : ℕ) (F : (ℕ → ℕ) → (ℕ → ℕ) → G) (x : Finset ℕ × ℕ) : G :=
  ((-1) ^ jH x * sgn (p - 1) x.1) • F (fun y => skp (jH x) (lv x.1 y)) (fun y => y - lv x.1 y)

/-- The shuffle term of the face `jV x` of the second simplex. -/
def wV (p : ℕ) (F : (ℕ → ℕ) → (ℕ → ℕ) → G) (x : Finset ℕ × ℕ) : G :=
  ((-1) ^ p * (-1) ^ jV x * sgn p x.1) • F (fun y => lv x.1 y) (fun y => skp (jV x) (y - lv x.1 y))

variable (n : ℕ) {F : (ℕ → ℕ) → (ℕ → ℕ) → G}
  (hF : ∀ f f' g g', (∀ x ≤ n, f x = f' x) → (∀ x ≤ n, g x = g' x) → F f g = F f' g')
include hF

theorem wH_eq {p : ℕ} (hp : 1 ≤ p) (x : Finset ℕ × ℕ) (hx : x.1 ⊆ range n) (hc : x.1.card = p - 1)
    (hi : x.2 ≤ n + 1) (hx2 : x.2 = 0 ∨ x.2 = n + 1 ∨ x.2 - 1 ∈ x.1) :
    wH p F x = w p F (insert (x.2 - 1) (x.1.image (skp (x.2 - 1))), x.2) := by
  obtain ⟨S', i⟩ := x
  simp only at hx hc hi hx2 ⊢
  unfold w wH jH
  dsimp only
  set r := i - 1 with hr
  have hL := lv_mono S'
  congr 1
  · have hnot : r ∉ S'.image (skp r) := by simp [skp_ne]
    unfold sgn
    rw [sum_insert hnot, sum_image fun a _ b _ h => skp_injective r h, sum_skp, hc,
      show p = (p - 1) + 1 by omega, sum_range_succ, ← pow_add, ← pow_add, Nat.add_sub_cancel]
    apply negpow
    have := lv_le_card S' r
    split_ifs with h0
    · have : lv S' r = 0 := by have := lv_le S' r; omega
      omega
    · omega
  · have C : i = 0 ∨ i = n + 1 ∨ lv S' (r + 1) = lv S' r + 1 := by
      rcases hx2 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by rw [lv_succ, if_pos h]))
    apply hF
    · intro y hy
      have A : r < y ∨ lv S' y ≤ lv S' r := by
        rcases Nat.lt_or_ge r y with h | h
        · exact Or.inl h
        · exact Or.inr (hL h)
      have B : y < r + 1 ∨ lv S' (r + 1) ≤ lv S' y := by
        rcases Nat.lt_or_ge y (r + 1) with h | h
        · exact Or.inl h
        · exact Or.inr (hL h)
      have D := lv_le S' y
      rw [lv_insert_image_skp]
      simp only [skp]
      split_ifs <;> (try simp only [Nat.add_sub_cancel]) <;> omega
    · intro y hy
      rw [lv_insert_image_skp]
      have D := lv_le S' y
      simp only [skp]
      split_ifs <;> (try simp only [Nat.add_sub_cancel]) <;> omega

theorem wV_eq {p : ℕ} (x : Finset ℕ × ℕ) (hx : x.1 ⊆ range n) (hc : x.1.card = p)
    (hi : x.2 ≤ n + 1) (hx2 : x.2 = 0 ∨ x.2 = n + 1 ∨ x.2 - 1 ∉ x.1) :
    wV p F x = w p F (x.1.image (skp (x.2 - 1)), x.2) := by
  obtain ⟨S', i⟩ := x
  simp only at hx hc hi hx2 ⊢
  unfold w wV jV
  dsimp only
  set r := i - 1 with hr
  have hL := lv_mono S'
  congr 1
  · unfold sgn
    rw [sum_image fun a _ b _ h => skp_injective r h, sum_skp, hc, ← pow_add, ← pow_add,
      ← pow_add]
    apply negpow
    have := lv_le_card S' r
    have := lv_le S' r
    split_ifs with h0
    · have : lv S' r = 0 := by omega
      omega
    · omega
  · have C : i = 0 ∨ i = n + 1 ∨ lv S' (r + 1) = lv S' r := by
      rcases hx2 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by rw [lv_succ, if_neg h]; rfl))
    apply hF
    · intro y hy
      rw [lv_image_skp]
      simp only [skp]
      split_ifs <;> (try simp only [Nat.add_sub_cancel]) <;> omega
    · intro y hy
      have A : r < y ∨ lv S' r ≤ lv S' y + (r - y) := by
        rcases Nat.lt_or_ge r y with h | h
        · exact Or.inl h
        · exact Or.inr (lv_le_add S' h)
      have B : y < r + 1 ∨ lv S' y ≤ lv S' (r + 1) + (y - (r + 1)) := by
        rcases Nat.lt_or_ge y (r + 1) with h | h
        · exact Or.inl h
        · exact Or.inr (lv_le_add S' h)
      have D := lv_le S' y
      have E := lv_le S' r
      rw [lv_image_skp]
      simp only [skp]
      split_ifs <;> (try simp only [Nat.add_sub_cancel]) <;> omega

omit hF in
theorem sum_corner (p : ℕ) : ∑ x ∈ (P n p).filter (isC n), w p F x = 0 := by
  refine sum_involution (fun x _ => (x.1.image (Equiv.swap (x.2 - 1) x.2), x.2)) ?_ ?_ ?_ ?_
  · rintro ⟨S, i⟩ hx
    simp only [P, isC, mem_filter, mem_product, mem_powersetCard, mem_range] at hx
    obtain ⟨-, hi1, hin, hc⟩ := hx
    unfold w
    dsimp only
    have hF' : ∀ y, lv (S.image (Equiv.swap (i - 1) i)) (skp i y) = lv S (skp i y) :=
      fun y => lv_image_swap S hi1 (skp_ne i y)
    simp only [hF']
    have key : sgn p (S.image (Equiv.swap (i - 1) i)) = - sgn p S := by
      unfold sgn
      by_cases h : i - 1 ∈ S
      · have := sum_image_swap S h (hc.1 h)
        rw [show ∑ x ∈ S.image (Equiv.swap (i - 1) i), x + ∑ m ∈ range p, m =
          (∑ x ∈ S, x + ∑ m ∈ range p, m) + 1 by omega, pow_succ]
        ring
      · have hiS : i ∈ S := by by_contra h'; exact h (hc.2 h')
        have := sum_image_swap S hiS h
        rw [Equiv.swap_comm] at this
        rw [show ∑ x ∈ S, x + ∑ m ∈ range p, m =
          (∑ x ∈ S.image (Equiv.swap (i - 1) i), x + ∑ m ∈ range p, m) + 1 by omega, pow_succ]
        ring
    rw [key, neg_mul, neg_smul, add_neg_cancel]
  · rintro ⟨S, i⟩ hx _ h
    simp only [P, isC, mem_filter, mem_product, mem_powersetCard, mem_range] at hx
    obtain ⟨-, hi1, hin, hc⟩ := hx
    simp only [Prod.mk.injEq, and_true] at h
    by_cases h1 : i - 1 ∈ S
    · apply hc.1 h1
      rw [← h, mem_image_swap, Equiv.swap_apply_right]; exact h1
    · have hiS : i ∈ S := by by_contra h'; exact h1 (hc.2 h')
      apply h1
      rw [← h, mem_image_swap, Equiv.swap_apply_left]; exact hiS
  · rintro ⟨S, i⟩ hx
    simp only [P, isC, mem_filter, mem_product, mem_powersetCard, mem_range] at hx ⊢
    obtain ⟨⟨⟨hS, hcard⟩, hi⟩, hi1, hin, hc⟩ := hx
    refine ⟨⟨⟨fun y hy => ?_, ?_⟩, hi⟩, hi1, hin, ?_⟩
    · rw [mem_image_swap] at hy
      have := mem_range.1 (hS hy)
      rw [Equiv.swap_apply_def] at this
      rw [mem_range]; split_ifs at this <;> omega
    · rw [card_image_of_injective _ (Equiv.injective _), hcard]
    · rw [mem_image_swap, mem_image_swap, Equiv.swap_apply_left, Equiv.swap_apply_right]
      tauto
  · rintro ⟨S, i⟩ _
    simp only [Prod.mk.injEq, and_true, image_image]
    conv_rhs => rw [← image_id (s := S)]
    exact image_congr fun x _ => Equiv.swap_apply_self _ _ _

/-- Delete the step `x.2 - 1` of the path. -/
def φ (x : Finset ℕ × ℕ) : Finset ℕ × ℕ := ((x.1.erase (x.2 - 1)).image (unskp (x.2 - 1)), x.2)

/-- The indices of the horizontal faces, after deleting the face's step. -/
def QH (n p : ℕ) : Finset (Finset ℕ × ℕ) :=
  ((range n).powersetCard (p - 1) ×ˢ range (n + 2)).filter
    fun x => x.2 = 0 ∨ x.2 = n + 1 ∨ x.2 - 1 ∈ x.1

/-- The indices of the vertical faces, after deleting the face's step. -/
def QV (n p : ℕ) : Finset (Finset ℕ × ℕ) :=
  ((range n).powersetCard p ×ˢ range (n + 2)).filter
    fun x => x.2 = 0 ∨ x.2 = n + 1 ∨ x.2 - 1 ∉ x.1

omit hF in
theorem φ_sub {S : Finset ℕ} {i : ℕ} (hS : S ⊆ range (n + 1)) (hi : i < n + 2) :
    (S.erase (i - 1)).image (unskp (i - 1)) ⊆ range n := by
  intro y hy
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
  have h1 := ne_of_mem_erase hz
  have h2 := mem_range.1 (hS (mem_of_mem_erase hz))
  rw [mem_range]; unfold unskp; split_ifs <;> omega

omit hF in
theorem φ_card (S : Finset ℕ) (r : ℕ) : ((S.erase r).image (unskp r)).card = (S.erase r).card :=
  card_image_of_injOn fun a ha b hb h => by
    rw [← skp_unskp (ne_of_mem_erase ha), ← skp_unskp (ne_of_mem_erase hb)]
    exact congrArg (skp r) h

theorem sum_H {p : ℕ} (hp : 1 ≤ p) :
    ∑ x ∈ (P n p).filter (isH n), w p F x = ∑ x ∈ QH n p, wH p F x := by
  have hi : ∀ x ∈ (P n p).filter (isH n), φ x ∈ QH n p := by
    rintro ⟨S, i⟩ hx
    simp only [P, isH, mem_filter, mem_product, mem_powersetCard, mem_range] at hx
    obtain ⟨⟨⟨hS, hc⟩, hi⟩, hr, hn⟩ := hx
    simp only [φ, QH, mem_filter, mem_product, mem_powersetCard, mem_range]
    refine ⟨⟨⟨φ_sub n hS hi, by rw [φ_card, card_erase_of_mem hr, hc]⟩, hi⟩, ?_⟩
    by_cases h0 : i = 0
    · exact Or.inl h0
    rcases hn with hn | hn
    · exact Or.inr (Or.inl hn)
    · refine Or.inr (Or.inr (mem_image.2 ⟨i, mem_erase.2 ⟨by omega, hn⟩, ?_⟩))
      unfold unskp; rw [if_neg (by omega)]
  have hj : ∀ x ∈ QH n p, (insert (x.2 - 1) (x.1.image (skp (x.2 - 1))), x.2) ∈
      (P n p).filter (isH n) := by
    rintro ⟨S, i⟩ hx
    simp only [QH, mem_filter, mem_product, mem_powersetCard, mem_range] at hx
    obtain ⟨⟨⟨hS, hc⟩, hi⟩, h3⟩ := hx
    simp only [P, isH, mem_filter, mem_product, mem_powersetCard, mem_range]
    refine ⟨⟨⟨?_, ?_⟩, hi⟩, mem_insert_self _ _, ?_⟩
    · intro y hy
      rcases mem_insert.1 hy with rfl | hy
      · rw [mem_range]; omega
      · obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
        have := mem_range.1 (hS hz)
        rw [mem_range]; unfold skp; split_ifs <;> omega
    · rw [card_insert_of_notMem (by simp [skp_ne]), card_image_of_injective _ (skp_injective _), hc]
      omega
    · by_cases h0 : i = 0
      · right; rw [h0]; exact mem_insert_self _ _
      rcases h3 with h | h | h
      · exact absurd h h0
      · left; exact h
      · right; refine mem_insert_of_mem (mem_image.2 ⟨_, h, ?_⟩)
        unfold skp; rw [if_neg (by omega)]; omega
  have linv : ∀ x ∈ (P n p).filter (isH n),
      (insert ((φ x).2 - 1) ((φ x).1.image (skp ((φ x).2 - 1))), (φ x).2) = x := by
    rintro ⟨S, i⟩ hx
    simp only [P, isH, mem_filter] at hx
    simp only [φ, image_skp_image_unskp, insert_erase hx.2.1]
  refine sum_nbij' φ (fun x => (insert (x.2 - 1) (x.1.image (skp (x.2 - 1))), x.2)) hi hj linv
    ?_ ?_
  · rintro ⟨S, i⟩ _
    simp only [φ]
    rw [erase_insert (by simp [skp_ne]), image_unskp_image_skp]
  · intro x hx
    have h := hi x hx
    simp only [QH, mem_filter, mem_product, mem_powersetCard, mem_range] at h
    rw [wH_eq n hF hp (φ x) h.1.1.1 h.1.1.2 (by omega) h.2, linv x hx]

theorem sum_V (p : ℕ) :
    ∑ x ∈ (P n p).filter (isV n), w p F x = ∑ x ∈ QV n p, wV p F x := by
  have hi : ∀ x ∈ (P n p).filter (isV n), φ x ∈ QV n p := by
    rintro ⟨S, i⟩ hx
    simp only [P, isV, mem_filter, mem_product, mem_powersetCard, mem_range] at hx
    obtain ⟨⟨⟨hS, hc⟩, hi⟩, hr, hn⟩ := hx
    simp only [φ, QV, mem_filter, mem_product, mem_powersetCard, mem_range]
    refine ⟨⟨⟨φ_sub n hS hi, by rw [φ_card, erase_eq_of_notMem hr, hc]⟩, hi⟩, ?_⟩
    by_cases h0 : i = 0
    · exact Or.inl h0
    rcases hn with hn | hn
    · exact Or.inr (Or.inl hn)
    · refine Or.inr (Or.inr fun h => ?_)
      obtain ⟨z, hz, e⟩ := mem_image.1 h
      have h1 := ne_of_mem_erase hz
      unfold unskp at e
      split_ifs at e with h2
      · omega
      · exact hn (by rw [show i = z by omega]; exact mem_of_mem_erase hz)
  have hj : ∀ x ∈ QV n p, (x.1.image (skp (x.2 - 1)), x.2) ∈ (P n p).filter (isV n) := by
    rintro ⟨S, i⟩ hx
    simp only [QV, mem_filter, mem_product, mem_powersetCard, mem_range] at hx
    obtain ⟨⟨⟨hS, hc⟩, hi⟩, h3⟩ := hx
    simp only [P, isV, mem_filter, mem_product, mem_powersetCard, mem_range]
    refine ⟨⟨⟨?_, ?_⟩, hi⟩, by simp [skp_ne], ?_⟩
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
      have := mem_range.1 (hS hz)
      rw [mem_range]; unfold skp; split_ifs <;> omega
    · rw [card_image_of_injective _ (skp_injective _), hc]
    · rcases h3 with h | h | h
      · right; rw [h]; simp [skp_ne]
      · left; exact h
      · right; intro h'
        obtain ⟨z, hz, e⟩ := mem_image.1 h'
        unfold skp at e
        split_ifs at e with h2
        · omega
        · exact h (by rw [show i - 1 = z by omega]; exact hz)
  have linv : ∀ x ∈ (P n p).filter (isV n), ((φ x).1.image (skp ((φ x).2 - 1)), (φ x).2) = x := by
    rintro ⟨S, i⟩ hx
    simp only [P, isV, mem_filter] at hx
    simp only [φ]; rw [image_skp_image_unskp, erase_eq_of_notMem hx.2.1]
  refine sum_nbij' φ (fun x => (x.1.image (skp (x.2 - 1)), x.2)) hi hj linv ?_ ?_
  · rintro ⟨S, i⟩ _
    simp only [φ]
    rw [erase_eq_of_notMem (by simp [skp_ne]), image_unskp_image_skp]
  · intro x hx
    have h := hi x hx
    simp only [QV, mem_filter, mem_product, mem_powersetCard, mem_range] at h
    rw [wV_eq n hF (φ x) h.1.1.1 h.1.1.2 (by omega) h.2, linv x hx]

end Core

section Reindex

variable {G : Type*} [AddCommGroup G]

theorem reindex_H (n : ℕ) (S' : Finset ℕ) (hS : S' ⊆ range n) (Gf : ℕ → G) :
    ∑ i ∈ (range (n + 2)).filter (fun i => i = 0 ∨ i = n + 1 ∨ i - 1 ∈ S'), Gf (jH (S', i)) =
      ∑ j ∈ range (S'.card + 2), Gf j := by
  have e : (range (n + 2)).filter (fun i => i = 0 ∨ i = n + 1 ∨ i - 1 ∈ S') =
      insert 0 (insert (n + 1) (S'.image (· + 1))) := by
    ext i
    simp only [mem_filter, mem_range, mem_insert, mem_image]
    constructor
    · rintro ⟨h1, h | h | h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · by_cases h0 : i = 0
        · exact Or.inl h0
        · exact Or.inr (Or.inr ⟨i - 1, h, by omega⟩)
    · rintro (h | h | ⟨k, hk, rfl⟩)
      · exact ⟨by omega, Or.inl h⟩
      · exact ⟨by omega, Or.inr (Or.inl h)⟩
      · have := mem_range.1 (hS hk)
        exact ⟨by omega, Or.inr (Or.inr (by rw [Nat.add_sub_cancel]; exact hk))⟩
  have h1 : (n + 1) ∉ S'.image (· + 1) := by
    intro h; obtain ⟨k, hk, e⟩ := mem_image.1 h
    have := mem_range.1 (hS hk); omega
  have h0 : 0 ∉ insert (n + 1) (S'.image (· + 1)) := by
    simp only [mem_insert, mem_image]; omega
  rw [e, sum_insert h0, sum_insert h1, sum_image fun a _ b _ h => by simpa using h]
  have e1 : ∀ k ∈ S', Gf (jH (S', k + 1)) = Gf (lv S' k + 1) := fun k _ => by simp [jH]
  rw [sum_congr rfl e1, sum_lv S' (fun j => Gf (j + 1)), sum_range_succ', sum_range_succ]
  simp only [jH, if_true, Nat.add_sub_cancel, lv_of_subset hS le_rfl]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
  abel

theorem reindex_V (n : ℕ) (S' : Finset ℕ) (hS : S' ⊆ range n) (Gf : ℕ → G) :
    ∑ i ∈ (range (n + 2)).filter (fun i => i = 0 ∨ i = n + 1 ∨ i - 1 ∉ S'), Gf (jV (S', i)) =
      ∑ j ∈ range (n - S'.card + 2), Gf j := by
  have e : (range (n + 2)).filter (fun i => i = 0 ∨ i = n + 1 ∨ i - 1 ∉ S') =
      insert 0 (insert (n + 1) ((range n \ S').image (· + 1))) := by
    ext i
    simp only [mem_filter, mem_range, mem_insert, mem_image, mem_sdiff]
    constructor
    · rintro ⟨h1, h | h | h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · by_cases h0 : i = 0
        · exact Or.inl h0
        · by_cases h2 : i = n + 1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr ⟨i - 1, ⟨by omega, h⟩, by omega⟩)
    · rintro (h | h | ⟨k, ⟨hk, hk'⟩, rfl⟩)
      · exact ⟨by omega, Or.inl h⟩
      · exact ⟨by omega, Or.inr (Or.inl h)⟩
      · exact ⟨by omega, Or.inr (Or.inr (by rw [Nat.add_sub_cancel]; exact hk'))⟩
  have h1 : (n + 1) ∉ (range n \ S').image (· + 1) := by
    intro h; obtain ⟨k, hk, e⟩ := mem_image.1 h
    have := mem_range.1 (mem_sdiff.1 hk).1; omega
  have h0 : 0 ∉ insert (n + 1) ((range n \ S').image (· + 1)) := by
    simp only [mem_insert, mem_image]; omega
  rw [e, sum_insert h0, sum_insert h1, sum_image fun a _ b _ h => by simpa using h]
  have e1 : ∀ k ∈ range n \ S', Gf (jV (S', k + 1)) = Gf (lv (range n \ S') k + 1) := fun k hk => by
    have := lv_compl S' k (le_of_lt (mem_range.1 (mem_sdiff.1 hk).1))
    simp only [jV, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
    congr 1; omega
  have hc : (range n \ S').card = n - S'.card := by rw [card_sdiff_of_subset hS, card_range]
  rw [sum_congr rfl e1, sum_lv _ (fun j => Gf (j + 1)), hc, sum_range_succ', sum_range_succ]
  simp only [jV, if_true, Nat.add_sub_cancel, lv_of_subset hS le_rfl]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
  have : n - S'.card + 1 = n - S'.card + 1 := rfl
  abel

end Reindex

end EZ

namespace EZ

section Main

variable {G : Type*} [AddCommGroup G] (n : ℕ) {F : (ℕ → ℕ) → (ℕ → ℕ) → G}
  (hF : ∀ f f' g g', (∀ x ≤ n, f x = f' x) → (∀ x ≤ n, g x = g' x) → F f g = F f' g')
include hF

/-- The boundary of the shuffle sum: the faces at corners cancel in pairs, the faces inside a
horizontal (vertical) run are the shuffles of a face of the first (second) simplex. -/
theorem shuffle_boundary {p q : ℕ} (hpq : p + q = n + 1) :
    ∑ x ∈ P n p, w p F x =
      (if p = 0 then 0 else ∑ j ∈ range (p + 1), (-1 : ℤ) ^ j •
        ∑ S' ∈ (range n).powersetCard (p - 1), sgn (p - 1) S' •
          F (fun y => skp j (lv S' y)) (fun y => y - lv S' y)) +
      (-1 : ℤ) ^ p • (if q = 0 then 0 else ∑ j ∈ range (q + 1), (-1 : ℤ) ^ j •
        ∑ S' ∈ (range n).powersetCard p, sgn p S' •
          F (fun y => lv S' y) (fun y => skp j (y - lv S' y))) := by
  rw [← sum_filter_add_sum_filter_not (P n p) (isC n), sum_corner, zero_add,
    ← sum_filter_add_sum_filter_not _ (isH n), filter_filter, filter_filter]
  have eH : (P n p).filter (fun x => ¬isC n x ∧ isH n x) = (P n p).filter (isH n) := by
    refine filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨fun hc => ?_, h⟩⟩
    unfold isC at hc; unfold isH at h
    rcases h.2 with h2 | h2
    · omega
    · exact hc.2.2.1 h.1 h2
  have eV : (P n p).filter (fun x => ¬isC n x ∧ ¬isH n x) = (P n p).filter (isV n) := by
    refine filter_congr fun x hx => ?_
    obtain ⟨S, i⟩ := x
    simp only [P, mem_product, mem_range] at hx
    unfold isC isH isV
    dsimp only
    rcases i with _ | i
    · simp only [Nat.zero_sub]; tauto
    · simp only [Nat.add_sub_cancel]
      by_cases h1 : i ∈ S <;> by_cases h2 : i + 1 ∈ S <;> simp [h1, h2] <;> omega
  rw [eH, eV]
  congr 1
  · by_cases hp : p = 0
    · rw [if_pos hp]
      refine sum_eq_zero fun x hx => ?_
      simp only [P, isH, mem_filter, mem_product, mem_powersetCard] at hx
      rw [hp, card_eq_zero] at hx
      rw [hx.1.1.2] at hx
      exact absurd hx.2.1 (notMem_empty _)
    · rw [sum_H n hF (by omega), if_neg hp, QH, sum_filter, sum_product]
      simp only [smul_sum, smul_smul]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun S' hS' => ?_
      rw [← sum_filter]
      have hS := mem_powersetCard.1 hS'
      have := reindex_H n S' hS.1 (fun j => ((-1 : ℤ) ^ j * sgn (p - 1) S') •
        F (fun y => skp j (lv S' y)) (fun y => y - lv S' y))
      rw [hS.2, show p - 1 + 2 = p + 1 by omega] at this
      exact this
  · rw [sum_V n hF p]
    by_cases hq : q = 0
    · rw [if_pos hq, smul_zero]
      have : (range n).powersetCard p = ∅ := powersetCard_eq_empty.2 (by simp; omega)
      simp [QV, this]
    · rw [if_neg hq, QV, sum_filter, sum_product]
      simp only [smul_sum, smul_smul, ← mul_assoc]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun S' hS' => ?_
      rw [← sum_filter]
      have hS := mem_powersetCard.1 hS'
      have := reindex_V n S' hS.1 (fun j => ((-1 : ℤ) ^ p * (-1 : ℤ) ^ j * sgn p S') •
        F (fun y => lv S' y) (fun y => skp j (y - lv S' y)))
      rw [hS.2, show n - p + 2 = q + 1 by omega] at this
      exact this

end Main

end EZ

end ShuffleCore

section Shuffle

open Finset

variable (R) {K L M : SSet.{u}} (pr : ∀ n : ℕ, K _⦋n⦌ → L _⦋n⦌ → M _⦋n⦌)

open Classical in
/-- The elementary chain of the simplex `(a ∘ f, b ∘ g)` of `M` (zero unless `f`, `g` are
monotone). -/
def Fmk' (n p q : ℕ) (a : K _⦋p⦌) (b : L _⦋q⦌) (f g : ℕ → ℕ) :
    ModuleCat.of R R ⟶ (M.chainComplex (ModuleCat.of R R)).X n :=
  if h : Monotone f ∧ Monotone g then
    M.ιChainComplex (R := ModuleCat.of R R)
      (pr _ (K.map (gop n p f h.1).op a) (L.map (gop n q g h.2).op b))
  else 0

/-- `Fmk'` of `f`, `g` read on `[0, n]` only. -/
def Fmk (n p q : ℕ) (a : K _⦋p⦌) (b : L _⦋q⦌) (f g : ℕ → ℕ) :
    ModuleCat.of R R ⟶ (M.chainComplex (ModuleCat.of R R)).X n :=
  Fmk' R pr n p q a b (fun x => f (min x n)) (fun x => g (min x n))

/-- The shuffle sum `∑_{(μ, ν)} sgn(μ, ν) (s_ν a, s_μ b)` of a `p`-simplex and a `q`-simplex,
in degree `n = p + q`. -/
def ezF (n p q : ℕ) (a : K _⦋p⦌) (b : L _⦋q⦌) :
    ModuleCat.of R R ⟶ (M.chainComplex (ModuleCat.of R R)).X n :=
  ∑ S ∈ (range n).powersetCard p, EZ.sgn p S •
    Fmk R pr n p q a b (EZ.lv S) (fun x => x - EZ.lv S x)

variable {R pr}

theorem EZ.bmono (S : Finset ℕ) : Monotone fun x => x - EZ.lv S x :=
  monotone_nat_of_le_succ fun x => by
    have := EZ.lv_succ S x
    have := EZ.lv_le S x
    split_ifs at * <;> omega

theorem Fmk_eq {n p q : ℕ} (a : K _⦋p⦌) (b : L _⦋q⦌) {f g : ℕ → ℕ} (hf : Monotone f)
    (hg : Monotone g) :
    Fmk R pr n p q a b f g = M.ιChainComplex (R := ModuleCat.of R R)
      (pr _ (K.map (gop n p f hf).op a) (L.map (gop n q g hg).op b)) := by
  have hf' : Monotone fun x => f (min x n) := hf.comp fun _ _ h => min_le_min_right n h
  have hg' : Monotone fun x => g (min x n) := hg.comp fun _ _ h => min_le_min_right n h
  rw [Fmk, Fmk', dif_pos ⟨hf', hg'⟩, gop_ext hf' hf (fun i hi => by rw [min_eq_left hi]),
    gop_ext hg' hg (fun i hi => by rw [min_eq_left hi])]

theorem Fmk_congr {n p q : ℕ} (a : K _⦋p⦌) (b : L _⦋q⦌) (f f' g g' : ℕ → ℕ)
    (hf : ∀ x ≤ n, f x = f' x) (hg : ∀ x ≤ n, g x = g' x) :
    Fmk R pr n p q a b f g = Fmk R pr n p q a b f' g' := by
  have e1 : (fun x => f (min x n)) = fun x => f' (min x n) :=
    funext fun x => hf _ (min_le_right _ _)
  have e2 : (fun x => g (min x n)) = fun x => g' (min x n) :=
    funext fun x => hg _ (min_le_right _ _)
  unfold Fmk; rw [e1, e2]

theorem Fmk_eq_of {n p q : ℕ} (a : K _⦋p⦌) (b : L _⦋q⦌) {f f' g g' : ℕ → ℕ} (hf : Monotone f)
    (hf' : Monotone f') (hg : Monotone g) (hg' : Monotone g')
    (ef : ∀ x ≤ n, min (f x) p = min (f' x) p) (eg : ∀ x ≤ n, min (g x) q = min (g' x) q) :
    M.ιChainComplex (R := ModuleCat.of R R)
      (pr n (K.map (gop n p f hf).op a) (L.map (gop n q g hg).op b)) =
      Fmk R pr n p q a b f' g' := by
  rw [Fmk_eq a b hf' hg', gop_ext hf hf' ef, gop_ext hg hg' eg]

variable (hpr : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (a : K _⦋n⦌) (b : L _⦋n⦌),
  M.map θ.op (pr _ a b) = pr _ (K.map θ.op a) (L.map θ.op b))
include hpr in
theorem ezF_d {n p q : ℕ} (a : K _⦋p⦌) (b : L _⦋q⦌) :
    ezF R pr (n + 1) p q a b ≫ (M.chainComplex (ModuleCat.of R R)).d (n + 1) n =
      ∑ x ∈ EZ.P n p, EZ.w p (Fmk R pr n p q a b) x := by
  rw [ezF, Preadditive.sum_comp, EZ.P, sum_product]
  refine sum_congr rfl fun S _ => ?_
  rw [Preadditive.zsmul_comp, Fmk_eq a b (EZ.lv_mono S) (EZ.bmono S), ι_d_gop, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_smul, hpr, map_map_gop, map_map_gop]
  unfold EZ.w
  congr 1
  exact Fmk_eq_of a b _ ((EZ.lv_mono S).comp (skip_mono i)) _ ((EZ.bmono S).comp (skip_mono i))
    (fun x hx => by
      rw [min_eq_left (a := if x < i then x else x + 1) (by split_ifs <;> omega)]; try rfl)
    (fun x hx => by
      rw [min_eq_left (a := if x < i then x else x + 1) (by split_ifs <;> omega)]; try rfl)

theorem Fmk_faceK {n p q : ℕ} (a : K _⦋p⦌) (b : L _⦋q⦌) (j : ℕ) (S : Finset ℕ)
    (hS : ∀ y, EZ.lv S y ≤ p - 1) :
    Fmk R pr n (p - 1) q (K.map (gop (p - 1) p _ (skip_mono j)).op a) b (EZ.lv S)
        (fun x => x - EZ.lv S x) =
      Fmk R pr n p q a b (fun y => EZ.skp j (EZ.lv S y)) (fun x => x - EZ.lv S x) := by
  rw [Fmk_eq _ b (EZ.lv_mono S) (EZ.bmono S), map_map_gop]
  exact Fmk_eq_of a b _ ((skip_mono j).comp (EZ.lv_mono S)) _ (EZ.bmono S)
    (fun x _ => by rw [min_eq_left (a := EZ.lv S x) (hS x)]; try rfl) (fun x _ => rfl)

theorem Fmk_faceL {n p q : ℕ} (a : K _⦋p⦌) (b : L _⦋q⦌) (j : ℕ) (S : Finset ℕ)
    (hS : ∀ y ≤ n, y - EZ.lv S y ≤ q - 1) :
    Fmk R pr n p (q - 1) a (L.map (gop (q - 1) q _ (skip_mono j)).op b) (EZ.lv S)
        (fun x => x - EZ.lv S x) =
      Fmk R pr n p q a b (EZ.lv S) (fun y => EZ.skp j (y - EZ.lv S y)) := by
  rw [Fmk_eq a _ (EZ.lv_mono S) (EZ.bmono S), map_map_gop]
  exact Fmk_eq_of a b _ (EZ.lv_mono S) _ ((skip_mono j).comp (EZ.bmono S)) (fun x _ => rfl)
    (fun x hx => by rw [min_eq_left (a := x - EZ.lv S x) (hS x hx)]; try rfl)

variable (R pr) in
/-- The shuffle map on the summand `C_p K ⊗ C_q L`, `a ⊗ b ↦ ezF a b`. -/
def ezPQ (n p q : ℕ) : (K.chainComplex (ModuleCat.of R R)).X p ⊗
    (L.chainComplex (ModuleCat.of R R)).X q ⟶ (M.chainComplex (ModuleCat.of R R)).X n :=
  MonoidalClosed.uncurry (Sigma.desc fun b : L _⦋q⦌ =>
    MonoidalClosed.curry ((ρ_ _).hom ≫ Sigma.desc fun a : K _⦋p⦌ => ezF R pr n p q a b))

variable (R pr) in
/-- The shuffle map in degree `n`. -/
def ezX (n : ℕ) : (HomologicalComplex.tensorObj (K.chainComplex (ModuleCat.of R R))
    (L.chainComplex (ModuleCat.of R R))).X n ⟶ (M.chainComplex (ModuleCat.of R R)).X n :=
  HomologicalComplex.mapBifunctorDesc fun p q _ => ezPQ R pr n p q

omit [CommRing R] in
theorem sigma_uncurry {R : Type u} [CommRing R] {I J : Type u} {Z : ModuleCat.{u} R}
    (φ : I → J → (ModuleCat.of R R ⟶ Z)) (a : I) (b : J) :
    (Sigma.ι (fun _ : I => ModuleCat.of R R) a ⊗ₘ Sigma.ι (fun _ : J => ModuleCat.of R R) b) ≫
      MonoidalClosed.uncurry (Sigma.desc fun b => MonoidalClosed.curry
        ((ρ_ _).hom ≫ Sigma.desc fun a => φ a b)) = (ρ_ _).hom ≫ φ a b := by
  rw [tensorHom_def, Category.assoc, ← MonoidalClosed.uncurry_natural_left, Sigma.ι_desc,
    MonoidalClosed.uncurry_curry, ← Category.assoc]
  erw [rightUnitor_naturality]
  rw [Category.assoc, Sigma.ι_desc]

omit [CommRing R] in
theorem sigma_tensor_ext {R : Type u} [CommRing R] {I J : Type u} {Z : ModuleCat.{u} R}
    {f g : (∐ fun _ : I => ModuleCat.of R R) ⊗ (∐ fun _ : J => ModuleCat.of R R) ⟶ Z}
    (h : ∀ a b, (Sigma.ι (fun _ : I => ModuleCat.of R R) a ⊗ₘ
      Sigma.ι (fun _ : J => ModuleCat.of R R) b) ≫ f = (Sigma.ι _ a ⊗ₘ Sigma.ι _ b) ≫ g) :
    f = g := by
  apply MonoidalClosed.curry_injective
  refine Sigma.hom_ext _ _ fun b => ?_
  rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
  congr 1
  rw [← cancel_epi (ρ_ _).inv]
  refine Sigma.hom_ext _ _ fun a => ?_
  have e : ∀ φ : _ ⟶ Z, Sigma.ι (fun _ : I => ModuleCat.of R R) a ≫ (ρ_ _).inv ≫
      _ ◁ Sigma.ι (fun _ : J => ModuleCat.of R R) b ≫ φ =
      (ρ_ _).inv ≫ (Sigma.ι (fun _ : I => ModuleCat.of R R) a ⊗ₘ
        Sigma.ι (fun _ : J => ModuleCat.of R R) b) ≫ φ := fun φ => by
    rw [tensorHom_def]; simp only [← Category.assoc, rightUnitor_inv_naturality]
  rw [e f, e g, h]

theorem T_ezX {n p q : ℕ} (h : p + q = n) (a : K _⦋p⦌) (b : L _⦋q⦌) :
    T R n a b ≫ ezX R pr n = ezF R pr n p q a b := by
  rw [T, HomologicalComplex.ιMapBifunctorOrZero_eq (K.chainComplex (ModuleCat.of R R))
    (L.chainComplex (ModuleCat.of R R)) _ _ _ _ _ h, Category.assoc, Category.assoc,
    ezX, HomologicalComplex.ι_mapBifunctorDesc, ezPQ]
  erw [sigma_uncurry (fun a b => ezF R pr n p q a b) a b]
  rw [show (ρ_ (ModuleCat.of R R)).hom = (λ_ (ModuleCat.of R R)).hom from
    (unitors_equal (C := ModuleCat.{u} R)).symm, Iso.inv_hom_id_assoc]

theorem tensorX_ext {n : ℕ} {Z : ModuleCat.{u} R}
    {f g : (HomologicalComplex.tensorObj (K.chainComplex (ModuleCat.of R R))
      (L.chainComplex (ModuleCat.of R R))).X n ⟶ Z}
    (h : ∀ p q (_ : p + q = n) (a : K _⦋p⦌) (b : L _⦋q⦌), T R n a b ≫ f = T R n a b ≫ g) :
    f = g := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  apply sigma_tensor_ext (I := K _⦋p⦌) (J := L _⦋q⦌)
  intro a b
  have := h p q hpq a b
  rw [T, HomologicalComplex.ιMapBifunctorOrZero_eq (K.chainComplex (ModuleCat.of R R))
    (L.chainComplex (ModuleCat.of R R)) _ _ _ _ _ hpq] at this
  simp only [Category.assoc] at this
  exact (cancel_epi _).1 this

variable (R pr) in
/-- The Eilenberg–Zilber shuffle map `C_*K ⊗ C_*L → C_*M`, `a ⊗ b ↦ ∑ ± (s_ν a, s_μ b)`. -/
def ezHom : HomologicalComplex.tensorObj (K.chainComplex (ModuleCat.of R R))
    (L.chainComplex (ModuleCat.of R R)) ⟶ M.chainComplex (ModuleCat.of R R) where
  f n := ezX R pr n
  comm' := by
    rintro i n (rfl : n + 1 = i)
    apply tensorX_ext
    intro p q hpq a b
    rw [← Category.assoc, T_ezX hpq, ezF_d hpr,
      EZ.shuffle_boundary n (Fmk_congr (pr := pr) a b) hpq,
      ← Category.assoc, T_D n a b hpq, Preadditive.add_comp, Preadditive.sum_comp,
      Preadditive.zsmul_comp, Preadditive.sum_comp]
    congr 1
    · by_cases hp : p = 0
      · rw [if_pos hp]; symm
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Preadditive.zsmul_comp, T_eq_zero _ _ _ (by omega), zero_comp, smul_zero]
      · rw [if_neg hp]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Preadditive.zsmul_comp, T_ezX (by omega), ezF]
        congr 1
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [Fmk_faceK a b j S fun y =>
          (EZ.lv_le_card S y).trans (Finset.mem_powersetCard.1 hS).2.le]
    · congr 1
      by_cases hq : q = 0
      · rw [if_pos hq]; symm
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Preadditive.zsmul_comp, T_eq_zero _ _ _ (by omega), zero_comp, smul_zero]
      · rw [if_neg hq]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Preadditive.zsmul_comp, T_ezX (by omega), ezF]
        congr 1
        refine Finset.sum_congr rfl fun S hS => ?_
        have hS' := Finset.mem_powersetCard.1 hS
        rw [Fmk_faceL a b j S fun y hy => by
          have := EZ.lv_le_add S hy
          rw [EZ.lv_of_subset hS'.1 le_rfl, hS'.2] at this
          omega]

theorem ezHom_naturality {K' L' M' : SSet.{u}} (pr' : ∀ n : ℕ, K' _⦋n⦌ → L' _⦋n⦌ → M' _⦋n⦌)
    (hpr' : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (a : K' _⦋n⦌) (b : L' _⦋n⦌),
      M'.map θ.op (pr' _ a b) = pr' _ (K'.map θ.op a) (L'.map θ.op b))
    (φ : K ⟶ K') (ψ : L ⟶ L') (χ : M ⟶ M')
    (hχ : ∀ n (a : K _⦋n⦌) (b : L _⦋n⦌), χ.app _ (pr n a b) = pr' n (φ.app _ a) (ψ.app _ b)) :
    HomologicalComplex.tensorHom (SSet.chainComplexMap φ (ModuleCat.of R R))
        (SSet.chainComplexMap ψ (ModuleCat.of R R)) ≫ ezHom R pr' hpr' =
      ezHom R pr hpr ≫ SSet.chainComplexMap χ (ModuleCat.of R R) := by
  ext n : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  apply tensorX_ext
  intro p q hpq a b
  rw [← Category.assoc, T_map, ← Category.assoc]
  change T R n _ _ ≫ ezX R pr' n = (T R n a b ≫ ezX R pr n) ≫ _
  rw [T_ezX hpq, T_ezX hpq, ezF, ezF, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Preadditive.zsmul_comp, Fmk_eq _ _ (EZ.lv_mono S) (EZ.bmono S),
    Fmk_eq _ _ (EZ.lv_mono S) (EZ.bmono S)]
  erw [SSet.ι_chainComplexMap_f]
  rw [hχ, NatTrans.naturality_apply, NatTrans.naturality_apply]

end Shuffle

theorem gop_zero (f : ℕ → ℕ) (hf : Monotone f) : gop 0 0 f hf = 𝟙 _ :=
  (gop_ext hf monotone_id fun i _ => by simp).trans (gop_id 0)

end TopCat.CrossProductSanity.AW.ShufflePrep

namespace TopCat.CrossProductSanity.AW.ShufflePrep

variable (R : Type u) [CommRing R]

/-- The Eilenberg–Zilber shuffle map `B : S_*X ⊗ S_*Y → S_*(X × Y)`,
`B(σ ⊗ τ) = ∑_{(μ, ν)} sgn(μ, ν) (s_ν σ, s_μ τ)` over the `(p, q)`-shuffles, over any
commutative ring `R`. Catalogue: ht-def-cross-product-homology. -/
def shuffleMap_prepWitness : TopCat.TensorToProdChainMap R where
  app X Y := ezHom R (K := TopCat.toSSet.obj X) (L := TopCat.toSSet.obj Y)
    (M := TopCat.toSSet.obj (TopCat.of (X × Y))) (fun _ σ τ => TopCat.prodSimplex σ τ)
    (fun _ _ _ => rfl)
  naturality {X X' Y Y'} f g := ezHom_naturality _ _ _ (TopCat.toSSet.map f)
    (TopCat.toSSet.map g) (TopCat.toSSet.map (TopCat.ofHom (f.hom.prodMap g.hom)))
    (fun _ _ _ => rfl)
  app_zero X Y σ τ := by
    change (ezX R (fun _ σ τ => TopCat.prodSimplex σ τ) 0).hom
      ((HomologicalComplex.ιTensorObj ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of R R))
        ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of R R)) 0 0 0 rfl).hom
        (((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of R R) σ).hom 1 ⊗ₜ
          ((TopCat.toSSet.obj Y).ιChainComplex (R := ModuleCat.of R R) τ).hom 1)) = _
    rw [← T_zero_apply]
    change (T R 0 σ τ ≫ ezX R (fun _ σ τ => TopCat.prodSimplex σ τ) 0).hom 1 = _
    rw [T_ezX (rfl : 0 + 0 = 0), ezF, Finset.powersetCard_zero, Finset.sum_singleton,
      Fmk_eq _ _ (EZ.lv_mono _) (EZ.bmono _)]
    erw [gop_zero, gop_zero]
    simp only [EZ.sgn, Finset.sum_empty, Finset.range_zero, add_zero, pow_zero, one_smul, op_id,
      FunctorToTypes.map_id_apply]

end TopCat.CrossProductSanity.AW.ShufflePrep

namespace TopCat.CrossProductSanity

/-- The Eilenberg–Zilber shuffle map `S_*(X; ℤ) ⊗ S_*(Y; ℤ) → S_*(X × Y; ℤ)`,
`σ ⊗ τ ↦ ∑_{(μ, ν)} sgn(μ, ν) (s_ν σ, s_μ τ)`: a genuine Eilenberg–Zilber map `B` with integer
coefficients (Davis–Kirk, Definition 3.5); over the nontrivial ring `ℤ` it is not the zero family
(`TensorToProdChainMap.app_pt_ne_zero`).
Catalogue: ht-def-cross-product-homology. -/
def shuffleMapZ_prepWitness : TopCat.TensorToProdChainMap.{0} ℤ :=
  AW.ShufflePrep.shuffleMap_prepWitness ℤ

end TopCat.CrossProductSanity

namespace TopCat.CrossProductSanity

variable {R : Type u} [CommRing R]

variable (R) in
/-- The linear form `S_n(X; R) → R`, `σ ↦ f(σ)`, of a cochain `f` given on singular simplices
(Davis–Kirk's `S^n X = Hom_R(S_n X, R)`). -/
def cochainLin {X : TopCat.{u}} {n : ℕ} (f : (toSSet.obj X) _⦋n⦌ → R) :
    ((singularChainComplex R).obj X).X n →ₗ[R] R :=
  (Sigma.desc fun σ : (toSSet.obj X) _⦋n⦌ => f σ • 𝟙 (ModuleCat.of R R)).hom

/-- The linear form of a cochain `f` on an elementary chain `σ` is `f(σ)`. -/
theorem cochainLin_simplexChain {X : TopCat.{u}} {n : ℕ} (f : (toSSet.obj X) _⦋n⦌ → R)
    (σ : (toSSet.obj X) _⦋n⦌) : cochainLin R f (simplexChain R σ) = f σ := by
  change (Sigma.ι (fun _ : (toSSet.obj X) _⦋n⦌ => ModuleCat.of R R) σ ≫
    Sigma.desc fun σ : (toSSet.obj X) _⦋n⦌ => f σ • 𝟙 (ModuleCat.of R R)).hom 1 = f σ
  rw [Sigma.ι_desc]
  simp

/-- Transport of the elementary chain of a back face along an equality of degrees. -/
theorem XIsoOfEq_simplexChain_back {Y : TopCat.{u}} {n m q : ℕ} (h : m = q)
    (τ : (toSSet.obj Y) _⦋n⦌) :
    (((singularChainComplex R).obj Y).XIsoOfEq h).hom.hom
        (simplexChain R ((toSSet.obj Y).map (AW.back m n).op τ)) =
      simplexChain R ((toSSet.obj Y).map (AW.back q n).op τ) := by
  subst h
  rw [HomologicalComplex.XIsoOfEq_rfl]
  rfl

/-- The slant product for the Alexander–Whitney map, in every bidegree `(p, q)`, no sign:
`b \ σ = b((pr₂ σ)⌊p..p+q⌋) · (pr₁ σ)⌊0..p⌋`. -/
theorem slantProduct_alexanderWhitney_simplexChain {X Y : TopCat.{u}} (p q : ℕ)
    (b : ((singularChainComplex R).obj Y).X q →ₗ[R] R)
    (σ : (toSSet.obj (TopCat.of (X × Y))) _⦋p + q⦌) :
    slantProduct R (AW.alexanderWhitney R) p b (simplexChain R σ) =
      b (simplexChain R ((toSSet.obj Y).map (AW.back q (p + q)).op
        ((toSSet.map (AW.prr X Y)).app _ σ))) •
      simplexChain R ((toSSet.obj X).map (AW.front p (p + q)).op
        ((toSSet.map (AW.prl X Y)).app _ σ)) := by
  rw [slantProduct, LinearMap.comp_apply, alexanderWhitney_app_f_apply, AW.awF]
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply]
  erw [map_sum]
  rw [Finset.sum_eq_single p]
  · rw [T_apply _ _ (show p + (p + q - p) = p + q by omega)]
    erw [mapBifunctorDesc_ιTensorObj_apply]
    rw [dif_pos (show p + q - p = q by omega)]
    change partialEvaluation R X Y p q (((b ⊗ₜ _) ⊗ₜ _)) = _
    simp only [partialEvaluation, TensorProduct.lift.tmul, LinearMap.smulRightₗ_apply,
      LinearMap.smulRight_apply]
    erw [XIsoOfEq_simplexChain_back, HomologicalComplex.XIsoOfEq_rfl]
    rfl
  · intro k hk hkp
    rw [Finset.mem_range] at hk
    rw [T_apply _ _ (show k + (p + q - k) = p + q by omega)]
    erw [mapBifunctorDesc_ιTensorObj_apply]
    rw [dif_neg (show p + q - k ≠ q by omega)]
    rfl
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

end TopCat.CrossProductSanity
