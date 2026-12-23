import Canon.AlgebraicTopology.OrthogonalSpace.BoxProduct
import Canon.AlgebraicTopology.OrthogonalSpace.BoxProduct.Sanity
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Homeomorph.Lemmas

open CategoryTheory CoordLinearIsometryCat

namespace HT.Witnesses.AlgebraicTopology.OrthogonalSpace.BoxProduct

universe u

/-- `L(ℝⁿ, ℝᵏ)` is locally compact: a closed subspace of the matrices. -/
instance locallyCompact_hom (n k : CoordLinearIsometryCat) : LocallyCompactSpace (n ⟶ k) := by
  have : LocallyCompactSpace (Matrix (Fin k.dim) (Fin n.dim) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin k.dim → Fin n.dim → ℝ))
  exact (isClosed_eq ((continuous_id.matrix_transpose).matrix_mul continuous_id)
    continuous_const).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- Composition `L(a, b) × L(b, c) → L(a, c)` is continuous. -/
theorem continuous_comp_hom {a b c : CoordLinearIsometryCat} :
    Continuous fun p : (a ⟶ b) × (b ⟶ c) => p.1 ≫ p.2 :=
  ((continuous_subtype_val.comp continuous_snd).matrix_mul
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _

variable (X Y : _root_.OrthogonalSpace.{u})

/-- The generators `Σ_{n,m} L(ℝⁿ ⊕ ℝᵐ, V) × X(ℝⁿ) × Y(ℝᵐ)` of `(X ⊠ Y)(V)`. -/
abbrev Gen (V : CoordLinearIsometryCat) : Type u :=
  Σ p : CoordLinearIsometryCat × CoordLinearIsometryCat,
    ((⟨p.1.dim + p.2.dim⟩ : CoordLinearIsometryCat) ⟶ V) × X.obj.obj p.1 × Y.obj.obj p.2

/-- The coend relation `(φ, X(A) x, Y(B) y) ~ (φ ∘ (A ⊕ B), x, y)`. -/
inductive Rel (V : CoordLinearIsometryCat) : Gen X Y V → Gen X Y V → Prop
  | mk {n n' m m' : CoordLinearIsometryCat} (A : n ⟶ n') (B : m ⟶ m')
      (φ : (⟨n'.dim + m'.dim⟩ : CoordLinearIsometryCat) ⟶ V) (x : X.obj.obj n)
      (y : Y.obj.obj m) :
      Rel V ⟨(n', m'), φ, (X.obj.map A).hom x, (Y.obj.map B).hom y⟩
        ⟨(n, m), sumMap A B ≫ φ, x, y⟩

variable {X Y}

/-- Postcomposition `(φ, x, y) ↦ (ψ φ, x, y)` with `ψ : V → W`. -/
def act {V W : CoordLinearIsometryCat} (ψ : V ⟶ W) (s : Gen X Y V) : Gen X Y W :=
  ⟨s.1, s.2.1 ≫ ψ, s.2.2⟩

theorem act_rel {V W : CoordLinearIsometryCat} (ψ : V ⟶ W) {s t : Gen X Y V}
    (h : Rel X Y V s t) : Rel X Y W (act ψ s) (act ψ t) := by
  cases h with
  | mk A B φ x y =>
    have h' := Rel.mk (X := X) (Y := Y) A B (φ ≫ ψ) x y
    rw [← Category.assoc] at h'
    exact h'

theorem continuous_act_prod (V W : CoordLinearIsometryCat) :
    Continuous fun p : (V ⟶ W) × Gen X Y V => act p.1 p.2 := by
  have h : Continuous fun q : (Σ p : CoordLinearIsometryCat × CoordLinearIsometryCat,
      (((⟨p.1.dim + p.2.dim⟩ : CoordLinearIsometryCat) ⟶ V) × X.obj.obj p.1 × Y.obj.obj p.2) ×
        (V ⟶ W)) => (⟨q.1, q.2.1.1 ≫ q.2.2, q.2.1.2⟩ : Gen X Y W) :=
    continuous_sigma fun _ => continuous_sigmaMk.comp
      ((continuous_comp_hom.comp ((continuous_fst.comp continuous_fst).prodMk
        continuous_snd)).prodMk (continuous_snd.comp continuous_fst))
  exact (h.comp (Homeomorph.sigmaProdDistrib).continuous).comp continuous_swap

/-- Generators with equal embeddings give equal classes. -/
theorem mk_congr {V : CoordLinearIsometryCat} (i : CoordLinearIsometryCat × CoordLinearIsometryCat)
    {φ φ' : (⟨i.1.dim + i.2.dim⟩ : CoordLinearIsometryCat) ⟶ V} (h : φ = φ')
    (z : X.obj.obj i.1 × Y.obj.obj i.2) :
    Quot.mk (Rel X Y V) (⟨i, φ, z⟩ : Gen X Y V) = Quot.mk (Rel X Y V) ⟨i, φ', z⟩ := by
  rw [h]

variable (X Y)

/-- The functor `V ↦ (X ⊠ Y)(V)` on `ℒ`. -/
def dayFunctor : CoordLinearIsometryCat ⥤ TopCat.{u} where
  obj V := TopCat.of (Quot (Rel X Y V))
  map ψ := TopCat.ofHom ⟨Quot.lift (fun s => Quot.mk _ (act ψ s))
      (fun _ _ h => Quot.sound (act_rel ψ h)),
    continuous_quot_lift _ (continuous_quot_mk.comp
      ((continuous_act_prod _ _).comp (continuous_const.prodMk continuous_id)))⟩
  map_id _ := TopCat.ext fun q => Quot.inductionOn q fun ⟨i, φ, z⟩ =>
    mk_congr i (Category.comp_id φ) z
  map_comp ψ χ := TopCat.ext fun q => Quot.inductionOn q fun ⟨i, φ, z⟩ =>
    mk_congr i (Category.assoc φ ψ χ).symm z

theorem dayFunctor_isContinuous : _root_.OrthogonalSpace.IsContinuous (dayFunctor X Y) :=
  fun V W => isQuotientMap_quot_mk.continuous_lift_prod_right
    (continuous_quot_mk.comp (continuous_act_prod (X := X) (Y := Y) V W))

/-- The orthogonal space `X ⊠ Y`. -/
def dayObj : _root_.OrthogonalSpace.{u} := ⟨dayFunctor X Y, dayFunctor_isContinuous X Y⟩

/-- The bimorphism `i_{n,m}(x, y) = [1, x, y] : X(ℝⁿ) × Y(ℝᵐ) → (X ⊠ Y)(ℝⁿ ⊕ ℝᵐ)`. -/
def dayBimorphism : _root_.OrthogonalSpace.Bimorphism X Y (dayObj X Y) where
  app n m := ⟨fun p => Quot.mk (Rel X Y _) ⟨(n, m), 𝟙 _, p.1, p.2⟩,
    continuous_quot_mk.comp (continuous_sigmaMk.comp
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))⟩
  naturality {n n' m m'} A B x y := by
    exact (Quot.sound (Rel.mk A B (𝟙 _) x y)).trans (mk_congr (n, m)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (x, y))

/-- Every generator is a translate of a universal one: `[φ, x, y] = (X ⊠ Y)(φ) [1, x, y]`. -/
theorem mk_eq_map {V : CoordLinearIsometryCat} (s : Gen X Y V) :
    (Quot.mk (Rel X Y V) s : (dayObj X Y).obj.obj V) =
      ((dayObj X Y).obj.map s.2.1).hom
        ((dayBimorphism X Y).app s.1.1 s.1.2 (s.2.2.1, s.2.2.2)) := by
  obtain ⟨i, φ, x, y⟩ := s
  exact mk_congr i (Category.id_comp φ).symm (x, y)

variable {X Y}

/-- The morphism `X ⊠ Y → Z` representing a bimorphism `b`: `[φ, x, y] ↦ Z(φ) b(x, y)`. -/
def lift {Z : _root_.OrthogonalSpace.{u}} (b : _root_.OrthogonalSpace.Bimorphism X Y Z) :
    dayObj X Y ⟶ Z :=
  ObjectProperty.homMk
    { app V := TopCat.ofHom ⟨Quot.lift
          (fun s : Gen X Y V => (Z.obj.map s.2.1).hom (b.app s.1.1 s.1.2 (s.2.2.1, s.2.2.2)))
          (fun _ _ h => by
            cases h with
            | mk A B φ x y =>
              dsimp only
              rw [b.naturality, Z.obj.map_comp]
              rfl),
        continuous_quot_lift _ (continuous_sigma fun i => (Z.2 _ V).comp
          (continuous_fst.prodMk ((b.app i.1 i.2).continuous.comp continuous_snd)))⟩
      naturality V W ψ := TopCat.ext fun q => Quot.inductionOn q fun ⟨i, φ, x, y⟩ => by
        show (Z.obj.map (φ ≫ ψ)).hom _ = (Z.obj.map ψ).hom ((Z.obj.map φ).hom _)
        rw [Z.obj.map_comp]
        rfl }

/-- `i` is universal: `f ↦ f i` is a bijection `spc(X ⊠ Y, Z) → Bimor((X, Y), Z)`. -/
theorem dayBimorphism_isUniversal : (dayBimorphism X Y).IsUniversal := by
  intro Z
  refine ⟨fun f f' h => ?_, fun b => ⟨lift b, ?_⟩⟩
  · ext V q
    induction q using Quot.inductionOn with
    | h s =>
      have hs := congrArg (fun c : _root_.OrthogonalSpace.Bimorphism X Y Z =>
        (Z.obj.map s.2.1).hom (c.app s.1.1 s.1.2 (s.2.2.1, s.2.2.2))) h
      have nf := congrArg (fun g => g.hom ((dayBimorphism X Y).app s.1.1 s.1.2
        (s.2.2.1, s.2.2.2))) (f.hom.naturality s.2.1)
      have nf' := congrArg (fun g => g.hom ((dayBimorphism X Y).app s.1.1 s.1.2
        (s.2.2.1, s.2.2.2))) (f'.hom.naturality s.2.1)
      simp only [TopCat.hom_comp, ContinuousMap.comp_apply] at nf nf'
      change (f.hom.app V).hom (Quot.mk _ s) = (f'.hom.app V).hom (Quot.mk _ s)
      rw [mk_eq_map, nf, nf']
      exact hs
  · ext n m ⟨x, y⟩
    show (Z.obj.map (𝟙 _)).hom _ = _
    rw [Z.obj.map_id]
    rfl

/-- The Day convolution `(X ⊠ Y, i)`: a box product of any two orthogonal spaces. -/
def dayConvolution (X Y : _root_.OrthogonalSpace.{u}) : _root_.OrthogonalSpace.BoxProduct X Y where
  obj := dayObj X Y
  bimorphism := dayBimorphism X Y
  isUniversal := dayBimorphism_isUniversal

/-- The box product `L^{1,ℂ}_C ⊠ L^{1,ℂ}_C` of the complex semifree orthogonal space of the trivial
group on `ℂ¹` with itself, built as the Day convolution. -/
def boxProductComplexSemifree :
    _root_.OrthogonalSpace.BoxProduct
      (_root_.OrthogonalSpace.complexSemifree _root_.OrthogonalSpace.BoxProductSanity.trivRep)
      (_root_.OrthogonalSpace.complexSemifree _root_.OrthogonalSpace.BoxProductSanity.trivRep) :=
  dayConvolution _ _

end HT.Witnesses.AlgebraicTopology.OrthogonalSpace.BoxProduct

namespace HT.Witnesses.AlgebraicTopology.OrthogonalSpace.BoxProduct

open Matrix

universe u

theorem one_submatrix_mul {k n j : ℕ} (e : Fin k → Fin n) (M : Matrix (Fin n) (Fin j) ℝ) :
    (1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id * M = M.submatrix e id := by
  ext i l; simp [Matrix.mul_apply, Matrix.one_apply]

theorem mul_one_submatrix {k n j : ℕ} (e : Fin k ≃ Fin n) (M : Matrix (Fin j) (Fin k) ℝ) :
    M * (1 : Matrix (Fin n) (Fin n) ℝ).submatrix e id = M.submatrix id e.symm := by
  ext i l
  simp only [Matrix.mul_apply, submatrix_apply, id_eq, Matrix.one_apply]
  rw [← e.symm.sum_comp]
  simp

theorem ofEquiv_comp {n k j : ℕ} (e : Fin k ≃ Fin n) (e' : Fin j ≃ Fin k) :
    ofEquiv e ≫ ofEquiv e' = ofEquiv (e'.trans e) :=
  Subtype.ext (one_submatrix_mul _ _)

theorem ofEquiv_refl (n : ℕ) : ofEquiv (Equiv.refl (Fin n)) = 𝟙 _ :=
  Subtype.ext (by ext i j; simp [ofEquiv]; rfl)

theorem finAddFlip_trans (n m : ℕ) :
    (finAddFlip : Fin (n + m) ≃ Fin (m + n)).trans finAddFlip = Equiv.refl _ := by
  ext i; refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp

@[simp] theorem finAddFlip_symm_castAdd {n m : ℕ} (c : Fin m) :
    (finAddFlip : Fin (n + m) ≃ Fin (m + n)).symm (Fin.castAdd n c) = Fin.natAdd n c := by
  rw [Equiv.symm_apply_eq]; simp

@[simp] theorem finAddFlip_symm_natAdd {n m : ℕ} (c : Fin n) :
    (finAddFlip : Fin (n + m) ≃ Fin (m + n)).symm (Fin.natAdd m c) = Fin.castAdd m c := by
  rw [Equiv.symm_apply_eq]; simp

theorem sumMap_flip {n n' m m' : CoordLinearIsometryCat} (A : n ⟶ n') (B : m ⟶ m') :
    sumMap B A ≫ ofEquiv finAddFlip = ofEquiv finAddFlip ≫ sumMap A B := by
  apply Subtype.ext
  show (1 : Matrix _ _ ℝ).submatrix _ id * _ = _ * (1 : Matrix _ _ ℝ).submatrix _ id
  rw [one_submatrix_mul, mul_one_submatrix]
  ext i j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
    refine Fin.addCases (fun c => ?_) (fun d => ?_) j <;> simp [sumMap]

theorem map_map (Z : _root_.OrthogonalSpace.{u}) {a b c : CoordLinearIsometryCat} (f : a ⟶ b)
    (g : b ⟶ c) (z : Z.obj.obj a) :
    (Z.obj.map g).hom ((Z.obj.map f).hom z) = (Z.obj.map (f ≫ g)).hom z := by
  rw [Z.obj.map_comp]; rfl

theorem map_app {Z Z' : _root_.OrthogonalSpace.{u}} (h : Z ⟶ Z') {a b : CoordLinearIsometryCat}
    (f : a ⟶ b) (z : Z.obj.obj a) :
    (h.hom.app b).hom ((Z.obj.map f).hom z) = (Z'.obj.map f).hom ((h.hom.app a).hom z) :=
  congrArg (fun g => TopCat.Hom.hom g z) (h.hom.naturality f)

/-- The swapped bimorphism `(x, y) ↦ Z(τ) b(y, x)` of `b : (Y, X) → Z`. -/
def swapBimorphism {X Y Z : _root_.OrthogonalSpace.{u}}
    (b : _root_.OrthogonalSpace.Bimorphism Y X Z) : _root_.OrthogonalSpace.Bimorphism X Y Z where
  app n m := (Z.obj.map (ofEquiv finAddFlip)).hom.comp ((b.app m n).comp
    ⟨Prod.swap, continuous_swap⟩)
  naturality {n n' m m'} A B x y := by
    change (Z.obj.map (ofEquiv finAddFlip)).hom (b.app m' n' ((Y.obj.map B).hom y,
      (X.obj.map A).hom x)) = (Z.obj.map (sumMap A B)).hom ((Z.obj.map (ofEquiv finAddFlip)).hom
        (b.app m n (y, x)))
    rw [b.naturality, map_map, map_map, sumMap_flip]

theorem swapBimorphism_postcomp {X Y Z Z' : _root_.OrthogonalSpace.{u}}
    (b : _root_.OrthogonalSpace.Bimorphism Y X Z) (f : Z ⟶ Z') :
    (swapBimorphism b).postcomp f = swapBimorphism (b.postcomp f) := by
  ext n m ⟨x, y⟩
  exact map_app f _ _

theorem swapBimorphism_swapBimorphism {X Y Z : _root_.OrthogonalSpace.{u}}
    (b : _root_.OrthogonalSpace.Bimorphism X Y Z) : swapBimorphism (swapBimorphism b) = b := by
  ext n m ⟨x, y⟩
  change (Z.obj.map _).hom ((Z.obj.map _).hom _) = _
  rw [map_map, ofEquiv_comp, finAddFlip_trans, ofEquiv_refl, Z.obj.map_id]
  rfl

theorem postcomp_id {X Y Z : _root_.OrthogonalSpace.{u}}
    (b : _root_.OrthogonalSpace.Bimorphism X Y Z) : b.postcomp (𝟙 Z) = b := rfl

theorem postcomp_comp {X Y Z Z' Z'' : _root_.OrthogonalSpace.{u}}
    (b : _root_.OrthogonalSpace.Bimorphism X Y Z) (f : Z ⟶ Z') (g : Z' ⟶ Z'') :
    b.postcomp (f ≫ g) = (b.postcomp f).postcomp g := rfl

/-- The morphism out of a box product representing a bimorphism. -/
noncomputable def desc {X Y Z : _root_.OrthogonalSpace.{u}}
    (P : _root_.OrthogonalSpace.BoxProduct X Y)
    (b : _root_.OrthogonalSpace.Bimorphism X Y Z) : P.obj ⟶ Z :=
  ((P.isUniversal Z).2 b).choose

theorem desc_spec {X Y Z : _root_.OrthogonalSpace.{u}} (P : _root_.OrthogonalSpace.BoxProduct X Y)
    (b : _root_.OrthogonalSpace.Bimorphism X Y Z) : P.bimorphism.postcomp (desc P b) = b :=
  ((P.isUniversal Z).2 b).choose_spec

/-- The symmetry isomorphism `X ⊠ Y ≅ Y ⊠ X` of any two chosen box products. -/
noncomputable def braidingIso {X Y : _root_.OrthogonalSpace.{u}}
    (P : _root_.OrthogonalSpace.BoxProduct X Y)
    (Q : _root_.OrthogonalSpace.BoxProduct Y X) : P.obj ≅ Q.obj where
  hom := desc P (swapBimorphism Q.bimorphism)
  inv := desc Q (swapBimorphism P.bimorphism)
  hom_inv_id := (P.isUniversal _).1 <| by
    dsimp only
    rw [postcomp_comp, desc_spec, swapBimorphism_postcomp, desc_spec, swapBimorphism_swapBimorphism,
      postcomp_id]
  inv_hom_id := (Q.isUniversal _).1 <| by
    dsimp only
    rw [postcomp_comp, desc_spec, swapBimorphism_postcomp, desc_spec, swapBimorphism_swapBimorphism,
      postcomp_id]

theorem comp_val {a b c : CoordLinearIsometryCat} (f : a ⟶ b) (g : b ⟶ c) :
    (f ≫ g).1 = g.1 * f.1 := rfl

theorem id_val (a : CoordLinearIsometryCat) : (𝟙 a : a ⟶ a).1 = 1 := rfl

/-- `ℝ⁰ ⊕ ℝᵐ = ℝᵐ`, the coordinate identification `ℝ^{0+m} → ℝᵐ`. -/
def zeroAdd (m : CoordLinearIsometryCat) : (⟨0 + m.dim⟩ : CoordLinearIsometryCat) ⟶ m :=
  ofEquiv (finCongr (Nat.zero_add m.dim).symm)

/-- `ℝⁿ ⊕ ℝ⁰ = ℝⁿ`, the coordinate identification `ℝ^{n+0} → ℝⁿ`. -/
def addZero (n : CoordLinearIsometryCat) : (⟨n.dim + 0⟩ : CoordLinearIsometryCat) ⟶ n :=
  ofEquiv (finCongr (Nat.add_zero n.dim).symm)

theorem finSumFinEquiv_symm_cast_zero_add {m : ℕ} (h : m = 0 + m) (d : Fin m) :
    finSumFinEquiv.symm (Fin.cast h d) = Sum.inr d := by
  rw [show Fin.cast h d = Fin.natAdd 0 d from Fin.ext (Nat.zero_add _).symm]
  exact finSumFinEquiv_symm_apply_natAdd d

theorem finSumFinEquiv_symm_add_zero {n : ℕ} (d : Fin n) :
    (finSumFinEquiv.symm d : Fin n ⊕ Fin 0) = Sum.inl d :=
  finSumFinEquiv_symm_apply_castAdd d

theorem inr_natural {n n' m m' : CoordLinearIsometryCat} (A : n ⟶ n') (B : m ⟶ m') :
    B ≫ inr n' m' = inr n m ≫ sumMap A B := by
  apply Subtype.ext
  rw [comp_val, comp_val]
  ext i j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
    simp [inr, sumMap, Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply]

theorem inl_natural {n n' m m' : CoordLinearIsometryCat} (A : n ⟶ n') (B : m ⟶ m') :
    A ≫ inl n' m' = inl n m ≫ sumMap A B := by
  apply Subtype.ext
  rw [comp_val, comp_val]
  ext i j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
    simp [inl, sumMap, Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply]

theorem sumMap_zeroAdd {m m' : CoordLinearIsometryCat} (A : m ⟶ m') :
    sumMap (𝟙 (⟨0⟩ : CoordLinearIsometryCat)) A ≫ zeroAdd m' = zeroAdd m ≫ A := by
  apply Subtype.ext
  rw [comp_val, comp_val]
  ext i j
  refine Fin.addCases (fun a => a.elim0) (fun b => ?_) j
  simp [zeroAdd, ofEquiv, sumMap, Matrix.mul_apply, Matrix.one_apply, id_val,
    finSumFinEquiv_symm_cast_zero_add]

theorem zeroAdd_inr (n m : CoordLinearIsometryCat) :
    zeroAdd m ≫ inr n m =
      sumMap (OrthogonalSpace.BoxProductSanity.zeroEmb n) (𝟙 m) := by
  apply Subtype.ext
  rw [comp_val]
  ext i j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
    refine Fin.addCases (fun c => c.elim0) (fun d => ?_) j <;>
    simp [zeroAdd, ofEquiv, sumMap, inr, Matrix.mul_apply, Matrix.one_apply, id_val,
      finSumFinEquiv_symm_cast_zero_add,
      OrthogonalSpace.BoxProductSanity.zeroEmb]

theorem inr_zeroAdd (m : CoordLinearIsometryCat) : inr ⟨0⟩ m ≫ zeroAdd m = 𝟙 m := by
  apply Subtype.ext
  rw [comp_val]
  simp only [zeroAdd, ofEquiv, inr]
  rw [one_submatrix_mul]
  ext i j
  simp [Matrix.one_apply, id_val, finSumFinEquiv_symm_cast_zero_add]

theorem sumMap_addZero {n n' : CoordLinearIsometryCat} (A : n ⟶ n') :
    sumMap A (𝟙 (⟨0⟩ : CoordLinearIsometryCat)) ≫ addZero n' = addZero n ≫ A := by
  apply Subtype.ext
  rw [comp_val, comp_val]
  ext i j
  refine Fin.addCases (fun b => ?_) (fun a => a.elim0) j
  simp [addZero, ofEquiv, sumMap, Matrix.mul_apply, Matrix.one_apply, id_val,
    finSumFinEquiv_symm_add_zero]

theorem addZero_inl (n m : CoordLinearIsometryCat) :
    addZero n ≫ inl n m =
      sumMap (𝟙 n) (OrthogonalSpace.BoxProductSanity.zeroEmb m) := by
  apply Subtype.ext
  rw [comp_val]
  ext i j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
    refine Fin.addCases (fun d => ?_) (fun c => c.elim0) j <;>
    simp [addZero, ofEquiv, sumMap, inl, Matrix.mul_apply, Matrix.one_apply, id_val,
      finSumFinEquiv_symm_add_zero,
      OrthogonalSpace.BoxProductSanity.zeroEmb]

theorem inl_addZero (n : CoordLinearIsometryCat) : inl n ⟨0⟩ ≫ addZero n = 𝟙 n := by
  apply Subtype.ext
  rw [comp_val]
  simp only [addZero, ofEquiv, inl]
  rw [one_submatrix_mul]
  ext i j
  simp [Matrix.one_apply, id_val, finSumFinEquiv_symm_add_zero]

theorem desc_apply {X Y Z : _root_.OrthogonalSpace.{u}} (P : _root_.OrthogonalSpace.BoxProduct X Y)
    (b : _root_.OrthogonalSpace.Bimorphism X Y Z) (n m : CoordLinearIsometryCat) (x : X.obj.obj n)
    (y : Y.obj.obj m) :
    ((desc P b).hom.app _).hom (P.bimorphism.app n m (x, y)) = b.app n m (x, y) :=
  congrArg (fun c : _root_.OrthogonalSpace.Bimorphism X Y Z => c.app n m (x, y)) (desc_spec P b)

/-- The bimorphism `(1, Y) → Y`, `(∗, y) ↦ Y(i₂) y`. -/
def unitLBimorphism (Y : _root_.OrthogonalSpace.{u}) :
    _root_.OrthogonalSpace.Bimorphism _root_.OrthogonalSpace.point Y Y where
  app n m := ⟨fun p => (Y.obj.map (inr n m)).hom p.2,
    (Y.obj.map (inr n m)).hom.continuous.comp continuous_snd⟩
  naturality {n n' m m'} A B x y := by
    change (Y.obj.map (inr n' m')).hom ((Y.obj.map B).hom y) =
      (Y.obj.map (sumMap A B)).hom ((Y.obj.map (inr n m)).hom y)
    rw [map_map, map_map, inr_natural A B]

/-- `Y → 1 ⊠ Y`, `y ↦ (1 ⊠ Y)(ℝ^{0+m} = ℝᵐ) i(∗, y)`. -/
def unitLInv {Y : _root_.OrthogonalSpace.{u}}
    (P : _root_.OrthogonalSpace.BoxProduct _root_.OrthogonalSpace.point Y) : Y ⟶ P.obj :=
  ObjectProperty.homMk
    { app m := TopCat.ofHom ⟨fun y => (P.obj.obj.map (zeroAdd m)).hom
          (P.bimorphism.app ⟨0⟩ m (PUnit.unit, y)),
        (P.obj.obj.map (zeroAdd m)).hom.continuous.comp
          ((P.bimorphism.app ⟨0⟩ m).continuous.comp (continuous_const.prodMk continuous_id))⟩
      naturality m m' A := TopCat.ext fun y => by
        change (P.obj.obj.map (zeroAdd m')).hom (P.bimorphism.app ⟨0⟩ m' (PUnit.unit,
          (Y.obj.map A).hom y)) = (P.obj.obj.map A).hom ((P.obj.obj.map (zeroAdd m)).hom
            (P.bimorphism.app ⟨0⟩ m (PUnit.unit, y)))
        rw [show P.bimorphism.app ⟨0⟩ m' (PUnit.unit, (Y.obj.map A).hom y) = _ from
          P.bimorphism.naturality (𝟙 _) A PUnit.unit y, map_map, map_map, sumMap_zeroAdd] }

/-- The left unit isomorphism `1 ⊠ Y ≅ Y` of any chosen box product. -/
noncomputable def leftUnitorIso {Y : _root_.OrthogonalSpace.{u}}
    (P : _root_.OrthogonalSpace.BoxProduct _root_.OrthogonalSpace.point Y) : P.obj ≅ Y where
  hom := desc P (unitLBimorphism Y)
  inv := unitLInv P
  hom_inv_id := (P.isUniversal _).1 <| by
    dsimp only
    rw [postcomp_comp, desc_spec, postcomp_id]
    ext n m ⟨⟨⟩, y⟩
    change ((unitLInv P).hom.app _).hom ((Y.obj.map (inr n m)).hom y) = _
    rw [map_app]
    change (P.obj.obj.map (inr n m)).hom ((P.obj.obj.map (zeroAdd m)).hom
      (P.bimorphism.app ⟨0⟩ m (PUnit.unit, y))) = _
    rw [map_map, zeroAdd_inr]
    refine (P.bimorphism.naturality (OrthogonalSpace.BoxProductSanity.zeroEmb n) (𝟙 m) _
      y).symm.trans ?_
    exact congrArg (fun y => P.bimorphism.app n m (PUnit.unit, y))
      (congrArg (fun g => TopCat.Hom.hom g y) (Y.obj.map_id m))
  inv_hom_id := by
    ext m y
    change ((desc P (unitLBimorphism Y)).hom.app m).hom ((P.obj.obj.map (zeroAdd m)).hom
      (P.bimorphism.app ⟨0⟩ m (PUnit.unit, y))) = y
    rw [map_app]
    refine (congrArg (Y.obj.map (zeroAdd m)).hom
      (desc_apply P (unitLBimorphism Y) ⟨0⟩ m PUnit.unit y)).trans ?_
    change (Y.obj.map (zeroAdd m)).hom ((Y.obj.map (inr ⟨0⟩ m)).hom y) = y
    rw [map_map, inr_zeroAdd, Y.obj.map_id]
    rfl

/-- The bimorphism `(X, 1) → X`, `(x, ∗) ↦ X(i₁) x`. -/
def unitRBimorphism (X : _root_.OrthogonalSpace.{u}) :
    _root_.OrthogonalSpace.Bimorphism X _root_.OrthogonalSpace.point X where
  app n m := ⟨fun p => (X.obj.map (inl n m)).hom p.1,
    (X.obj.map (inl n m)).hom.continuous.comp continuous_fst⟩
  naturality {n n' m m'} A B x y := by
    change (X.obj.map (inl n' m')).hom ((X.obj.map A).hom x) =
      (X.obj.map (sumMap A B)).hom ((X.obj.map (inl n m)).hom x)
    rw [map_map, map_map, inl_natural A B]

/-- `X → X ⊠ 1`, `x ↦ (X ⊠ 1)(ℝ^{n+0} = ℝⁿ) i(x, ∗)`. -/
def unitRInv {X : _root_.OrthogonalSpace.{u}}
    (P : _root_.OrthogonalSpace.BoxProduct X _root_.OrthogonalSpace.point) : X ⟶ P.obj :=
  ObjectProperty.homMk
    { app n := TopCat.ofHom ⟨fun x => (P.obj.obj.map (addZero n)).hom
          (P.bimorphism.app n ⟨0⟩ (x, PUnit.unit)),
        (P.obj.obj.map (addZero n)).hom.continuous.comp
          ((P.bimorphism.app n ⟨0⟩).continuous.comp (continuous_id.prodMk continuous_const))⟩
      naturality n n' A := TopCat.ext fun x => by
        change (P.obj.obj.map (addZero n')).hom (P.bimorphism.app n' ⟨0⟩
          ((X.obj.map A).hom x, PUnit.unit)) = (P.obj.obj.map A).hom
            ((P.obj.obj.map (addZero n)).hom (P.bimorphism.app n ⟨0⟩ (x, PUnit.unit)))
        rw [show P.bimorphism.app n' ⟨0⟩ ((X.obj.map A).hom x, PUnit.unit) = _ from
          P.bimorphism.naturality A (𝟙 _) x PUnit.unit, map_map, map_map, sumMap_addZero] }

/-- The right unit isomorphism `X ⊠ 1 ≅ X` of any chosen box product. -/
noncomputable def rightUnitorIso {X : _root_.OrthogonalSpace.{u}}
    (P : _root_.OrthogonalSpace.BoxProduct X _root_.OrthogonalSpace.point) : P.obj ≅ X where
  hom := desc P (unitRBimorphism X)
  inv := unitRInv P
  hom_inv_id := (P.isUniversal _).1 <| by
    dsimp only
    rw [postcomp_comp, desc_spec, postcomp_id]
    ext n m ⟨x, ⟨⟩⟩
    change ((unitRInv P).hom.app _).hom ((X.obj.map (inl n m)).hom x) = _
    rw [map_app]
    change (P.obj.obj.map (inl n m)).hom ((P.obj.obj.map (addZero n)).hom
      (P.bimorphism.app n ⟨0⟩ (x, PUnit.unit))) = _
    rw [map_map, addZero_inl]
    refine (P.bimorphism.naturality (𝟙 n) (OrthogonalSpace.BoxProductSanity.zeroEmb m) x
      _).symm.trans ?_
    exact congrArg (fun x => P.bimorphism.app n m (x, PUnit.unit))
      (congrArg (fun g => TopCat.Hom.hom g x) (X.obj.map_id n))
  inv_hom_id := by
    ext n x
    change ((desc P (unitRBimorphism X)).hom.app n).hom ((P.obj.obj.map (addZero n)).hom
      (P.bimorphism.app n ⟨0⟩ (x, PUnit.unit))) = x
    rw [map_app]
    refine (congrArg (X.obj.map (addZero n)).hom
      (desc_apply P (unitRBimorphism X) n ⟨0⟩ x PUnit.unit)).trans ?_
    change (X.obj.map (addZero n)).hom ((X.obj.map (inl n ⟨0⟩)).hom x) = x
    rw [map_map, inl_addZero, X.obj.map_id]
    rfl

theorem braidingIso_spec {X Y : _root_.OrthogonalSpace.{u}}
    (P : _root_.OrthogonalSpace.BoxProduct X Y)
    (Q : _root_.OrthogonalSpace.BoxProduct Y X) (n m : CoordLinearIsometryCat) (x : X.obj.obj n)
    (y : Y.obj.obj m) : ((braidingIso P Q).hom.hom.app _).hom (P.bimorphism.app n m (x, y)) =
      (Q.obj.obj.map (ofEquiv finAddFlip)).hom (Q.bimorphism.app m n (y, x)) :=
  desc_apply P _ n m x y

theorem leftUnitorIso_spec {Y : _root_.OrthogonalSpace.{u}}
    (P : _root_.OrthogonalSpace.BoxProduct _root_.OrthogonalSpace.point Y)
    (n m : CoordLinearIsometryCat) (y : Y.obj.obj m) :
    ((leftUnitorIso P).hom.hom.app _).hom (P.bimorphism.app n m (PUnit.unit, y)) =
      (Y.obj.map (inr n m)).hom y :=
  desc_apply P _ n m PUnit.unit y

theorem rightUnitorIso_spec {X : _root_.OrthogonalSpace.{u}}
    (P : _root_.OrthogonalSpace.BoxProduct X _root_.OrthogonalSpace.point)
    (n m : CoordLinearIsometryCat) (x : X.obj.obj n) :
    ((rightUnitorIso P).hom.hom.app _).hom (P.bimorphism.app n m (x, PUnit.unit)) =
      (X.obj.map (inl n m)).hom x :=
  desc_apply P _ n m x PUnit.unit

end HT.Witnesses.AlgebraicTopology.OrthogonalSpace.BoxProduct
