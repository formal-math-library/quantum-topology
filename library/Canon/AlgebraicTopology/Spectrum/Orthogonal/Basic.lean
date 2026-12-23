import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.Complex
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Instances.Matrix

open CategoryTheory OnePoint
open scoped Matrix

universe u

structure MatrixGroupSpectrum (𝕜 : Type) [CommRing 𝕜] [TopologicalSpace 𝕜]
    (G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) 𝕜)) where
  X : ℕ → Type u
  [top : ∀ n, TopologicalSpace (X n)]
  base : ∀ n, X n
  act : ∀ n, G n → X n → X n
  σ : ∀ n m k, n + m = k → X n → OnePoint (Fin m → 𝕜) → X k
  act_one : ∀ n x, act n 1 x = x
  act_mul : ∀ n (A B : G n) x, act n (A * B) x = act n A (act n B x)
  act_base : ∀ n A, act n A (base n) = base n
  continuous_act : ∀ n, Continuous fun p : G n × X n => act n p.1 p.2
  continuous_σ : ∀ n m k (h : n + m = k),
    Continuous fun p : X n × OnePoint (Fin m → 𝕜) => σ n m k h p.1 p.2
  σ_base : ∀ n m k h v, σ n m k h (base n) v = base k
  σ_infty : ∀ n m k h x, σ n m k h x ∞ = base k
  σ_zero : ∀ n (x : X n), σ n 0 n rfl x ((0 : Fin 0 → 𝕜) : OnePoint (Fin 0 → 𝕜)) = x
  σ_assoc : ∀ n m p k l (h₁ : n + m = k) (h₂ : k + p = l) x (a : Fin m → 𝕜)
    (b : Fin p → 𝕜), σ k p l h₂ (σ n m k h₁ x a) b =
      σ n (m + p) l (by omega) x (Fin.append a b : Fin (m + p) → 𝕜)
  σ_equivariant : ∀ n m k (h : n + m = k) (A : G n) (B : G m) (C : G k),
    (C : Matrix (Fin k) (Fin k) 𝕜) = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks A.1 0 0 B.1) → ∀ x v,
    σ n m k h (act n A x) (OnePoint.map (B : Matrix (Fin m) (Fin m) 𝕜).mulVec v) =
      act k C (σ n m k h x v)

namespace MatrixGroupSpectrum
attribute [instance] MatrixGroupSpectrum.top
variable {𝕜 : Type} [CommRing 𝕜] [TopologicalSpace 𝕜]
  {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) 𝕜)}

structure Hom (X Y : MatrixGroupSpectrum.{u} 𝕜 G) where
  f : ∀ n, X.X n → Y.X n
  continuous_f : ∀ n, Continuous (f n)
  f_base : ∀ n, f n (X.base n) = Y.base n
  f_act : ∀ n A x, f n (X.act n A x) = Y.act n A (f n x)
  f_σ : ∀ n m k h x v, f k (X.σ n m k h x v) = Y.σ n m k h (f n x) v

instance : Category (MatrixGroupSpectrum.{u} 𝕜 G) where
  Hom := Hom
  id _ := ⟨fun _ => id, fun _ => continuous_id, fun _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl⟩
  comp φ ψ := ⟨fun n => ψ.f n ∘ φ.f n,
    fun n => (ψ.continuous_f n).comp (φ.continuous_f n),
    fun n => by simp only [Function.comp_apply, φ.f_base, ψ.f_base],
    fun n A x => by simp only [Function.comp_apply, φ.f_act, ψ.f_act],
    fun n m k h x v => by simp only [Function.comp_apply, φ.f_σ, ψ.f_σ]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def restrict {H : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) 𝕜)} (hHG : ∀ n, H n ≤ G n) :
    MatrixGroupSpectrum.{u} 𝕜 G ⥤ MatrixGroupSpectrum.{u} 𝕜 H where
  obj Y :=
    { X := Y.X, base := Y.base, σ := Y.σ, act := fun n A => Y.act n ⟨A, hHG n A.2⟩
      act_one := fun n x => Y.act_one n x
      act_mul := fun n A B => Y.act_mul n ⟨A, hHG n A.2⟩ ⟨B, hHG n B.2⟩
      act_base := fun n A => Y.act_base n _
      continuous_act := fun n => (Y.continuous_act n).comp
        ((continuous_subtype_val.subtype_mk fun A : H n => hHG n A.2).prodMap continuous_id)
      continuous_σ := Y.continuous_σ, σ_base := Y.σ_base, σ_infty := Y.σ_infty
      σ_zero := Y.σ_zero, σ_assoc := Y.σ_assoc
      σ_equivariant := fun n m k h A B C hC =>
        Y.σ_equivariant n m k h ⟨A, hHG n A.2⟩ ⟨B, hHG m B.2⟩ ⟨C, hHG k C.2⟩ hC }
  map φ := ⟨φ.f, φ.continuous_f, φ.f_base, fun n A => φ.f_act n _, φ.f_σ⟩

def evaluation (m : ℕ) : MatrixGroupSpectrum.{u} 𝕜 G ⥤ Type u where
  obj X := X.X m
  map φ := TypeCat.ofHom (φ.f m)

end MatrixGroupSpectrum

/-- A ring spectrum with actions of the matrix groups `G n`: a spectrum with associative products
`μ` of the levels and a unit `ι`. The products are continuous on the product topology of the levels,
and not only on its compactly generated refinement, for which see `FurtherNotions.OrthogonalRing`. -/
structure MatrixGroupRingSpectrum (𝕜 : Type) [CommRing 𝕜] [TopologicalSpace 𝕜]
    (G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) 𝕜))
    extends MatrixGroupSpectrum.{u} 𝕜 G where
  μ : ∀ n m k, n + m = k → X n → X m → X k
  ι : X 0
  continuous_μ : ∀ n m k (h : n + m = k), Continuous fun p : X n × X m => μ n m k h p.1 p.2
  μ_base : ∀ n m k h x y, μ n m k h (base n) y = base k ∧ μ n m k h x (base m) = base k
  μ_equivariant : ∀ n m k (h : n + m = k) (A : G n) (B : G m) (C : G k),
    (C : Matrix (Fin k) (Fin k) 𝕜) = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks A.1 0 0 B.1) → ∀ x y,
    μ n m k h (act n A x) (act m B y) = act k C (μ n m k h x y)
  μ_assoc : ∀ n m p k l (h₁ : n + m = k) (h₂ : k + p = l) x y z,
    μ k p l h₂ (μ n m k h₁ x y) z = μ n (m + p) l (by omega) x (μ m p (m + p) rfl y z)
  μ_unit : ∀ n (x : X n), μ 0 n n (Nat.zero_add n) ι x = x ∧ μ n 0 n rfl x ι = x
  σ_eq_μ : ∀ n m k h x v, σ n m k h x v = μ n m k h x (σ 0 m m (Nat.zero_add m) ι v)
  central : ∀ n (C : G (n + 1)),
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) = (finRotate (n + 1)).permMatrix 𝕜 → ∀ x t,
    μ n 1 (n + 1) rfl x (σ 0 1 1 rfl ι t) =
      act (n + 1) C (μ 1 n (n + 1) (Nat.add_comm 1 n) (σ 0 1 1 rfl ι t) x)

namespace MatrixGroupRingSpectrum
variable {𝕜 : Type} [CommRing 𝕜] [TopologicalSpace 𝕜]
  {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) 𝕜)}

structure Hom (R S : MatrixGroupRingSpectrum.{u} 𝕜 G) extends
    MatrixGroupSpectrum.Hom R.toMatrixGroupSpectrum S.toMatrixGroupSpectrum where
  f_μ : ∀ n m k h x y, f k (R.μ n m k h x y) = S.μ n m k h (f n x) (f m y)
  f_ι : f 0 R.ι = S.ι

instance : Category (MatrixGroupRingSpectrum.{u} 𝕜 G) where
  Hom := Hom
  id _ :=
    { f := fun _ => id, continuous_f := fun _ => continuous_id, f_base := fun _ => rfl
      f_act := fun _ _ _ => rfl, f_σ := fun _ _ _ _ _ _ => rfl, f_μ := fun _ _ _ _ _ _ => rfl
      f_ι := rfl }
  comp φ ψ :=
    { f := fun n => ψ.f n ∘ φ.f n
      continuous_f := fun n => (ψ.continuous_f n).comp (φ.continuous_f n)
      f_base := fun n => by simp only [Function.comp_apply, φ.f_base, ψ.f_base]
      f_act := fun n A x => by simp only [Function.comp_apply, φ.f_act, ψ.f_act]
      f_σ := fun n m k h x v => by simp only [Function.comp_apply, φ.f_σ, ψ.f_σ]
      f_μ := fun n m k h x y => by simp only [Function.comp_apply, φ.f_μ, ψ.f_μ]
      f_ι := by simp only [Function.comp_apply, φ.f_ι, ψ.f_ι] }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end MatrixGroupRingSpectrum

abbrev OrthogonalSpectrum := MatrixGroupSpectrum.{u} ℝ fun n => Matrix.orthogonalGroup (Fin n) ℝ

abbrev UnitarySpectrum := MatrixGroupSpectrum.{u} ℂ fun n => Matrix.unitaryGroup (Fin n) ℂ

abbrev OrthogonalRingSpectrum :=
  MatrixGroupRingSpectrum.{u} ℝ fun n => Matrix.orthogonalGroup (Fin n) ℝ

abbrev UnitaryRingSpectrum :=
  MatrixGroupRingSpectrum.{u} ℂ fun n => Matrix.unitaryGroup (Fin n) ℂ

namespace OrthogonalSpectrum

def toSymmetric : OrthogonalSpectrum.{u} ⥤
    MatrixGroupSpectrum.{u} ℝ fun n =>
      MonoidHom.mrange (Matrix.permMatrixHom (n := Fin n) (R := ℝ)) :=
  MatrixGroupSpectrum.restrict fun n A hA => by
    obtain ⟨s, rfl⟩ := MonoidHom.mem_mrange.1 hA
    rw [Matrix.mem_unitaryGroup_iff, Matrix.permMatrixHom_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix, inv_inv, ← Matrix.permMatrix_mul, mul_inv_cancel,
      Matrix.permMatrix_one]

noncomputable def prolongation [toSymmetric.{u}.IsRightAdjoint] := toSymmetric.{u}.leftAdjoint

noncomputable def free (m : ℕ) [(MatrixGroupSpectrum.evaluation.{u}
    (G := fun n => Matrix.orthogonalGroup (Fin n) ℝ) m).IsCorepresentable] :
    OrthogonalSpectrum.{u} :=
  (MatrixGroupSpectrum.evaluation m).coreprX

noncomputable def realifyMatrix (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →ₐ[ℝ] Matrix (Fin (n * 2)) (Fin (n * 2)) ℝ :=
  ((Matrix.reindexAlgEquiv ℝ ℝ finProdFinEquiv).toAlgHom.comp
    (Matrix.compAlgEquiv (Fin n) (Fin 2) ℝ ℝ).toAlgHom).comp
    (Algebra.leftMulMatrix Complex.basisOneI).mapMatrix

noncomputable def realifyVec (m : ℕ) : (Fin m → ℂ) ≃L[ℝ] (Fin (m * 2) → ℝ) :=
  ((LinearEquiv.piCongrRight fun _ => Complex.basisOneI.equivFun).trans
    ((LinearEquiv.curry ℝ ℝ (Fin m) (Fin 2)).symm.trans
      (LinearEquiv.funCongrLeft ℝ ℝ finProdFinEquiv.symm))).toContinuousLinearEquiv

noncomputable def realifyHom (n : ℕ) :
    Matrix.unitaryGroup (Fin n) ℂ →* Matrix.orthogonalGroup (Fin (n * 2)) ℝ where
  toFun A := ⟨realifyMatrix n (A : Matrix (Fin n) (Fin n) ℂ), by
    have he : ∀ (M : Matrix (Fin n) (Fin n) ℂ) i j, realifyMatrix n M i j =
        Algebra.leftMulMatrix Complex.basisOneI (M i.divNat j.divNat) i.modNat j.modNat :=
      fun _ _ _ => rfl
    have hstar : ∀ M : Matrix (Fin n) (Fin n) ℂ,
        realifyMatrix n (star M) = star (realifyMatrix n M) := by
      intro M
      ext i j
      simp only [he, Matrix.star_apply, star_trivial]
      rw [Algebra.leftMulMatrix_complex, Algebra.leftMulMatrix_complex]
      generalize i.modNat = a
      generalize j.modNat = b
      fin_cases a <;> fin_cases b <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.star_def,
          Complex.conj_re, Complex.conj_im, neg_neg]
    rw [Matrix.mem_unitaryGroup_iff', ← hstar, ← map_mul, (Matrix.mem_unitaryGroup_iff').1 A.2,
      map_one]⟩
  map_one' := Subtype.ext (map_one (realifyMatrix n))
  map_mul' A B := Subtype.ext (map_mul (realifyMatrix n) (A : Matrix (Fin n) (Fin n) ℂ) B)

noncomputable def toUnitary : OrthogonalSpectrum.{u} ⥤ UnitarySpectrum.{u} where
  obj Y :=
    have hv : ∀ {m : ℕ} (w : Fin m → ℂ) j,
        realifyVec m w j = Complex.basisOneI.repr (w j.divNat) j.modNat := fun _ _ => rfl
    have hmulVec : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ),
        realifyMatrix n M *ᵥ realifyVec n w = realifyVec n (M *ᵥ w) := by
      intro n M w
      have hM : ∀ i j, realifyMatrix n M i j = Algebra.leftMulMatrix Complex.basisOneI
          (M (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1)
          (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := fun _ _ => rfl
      have hw : ∀ (v : Fin n → ℂ) j, realifyVec n v j =
          Complex.basisOneI.repr (v (finProdFinEquiv.symm j).1) (finProdFinEquiv.symm j).2 :=
        fun _ _ => rfl
      funext i
      obtain ⟨⟨q, b⟩, rfl⟩ := finProdFinEquiv.surjective i
      rw [Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [hM, hw, Equiv.symm_apply_apply]
      rw [Matrix.mulVec, dotProduct, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Algebra.leftMulMatrix_mulVec_repr, Matrix.mulVec, dotProduct]
    have hext : ∀ {k : ℕ} {M N : Matrix (Fin (k * 2)) (Fin (k * 2)) ℝ},
        (∀ w, M *ᵥ realifyVec k w = N *ᵥ realifyVec k w) → M = N := fun h =>
      Matrix.toLin'.injective (LinearMap.ext fun v => by
        rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← (realifyVec _).apply_symm_apply v]
        exact h _)
    have happend : ∀ {m p k : ℕ} (h : m + p = k) (h' : m * 2 + p * 2 = k * 2)
        (a : Fin m → ℂ) (b : Fin p → ℂ), realifyVec k (Fin.append a b ∘ Fin.cast h.symm) =
          Fin.append (realifyVec m a) (realifyVec p b) ∘ Fin.cast h'.symm := by
      intro m p k h h' a b
      subst h
      funext j
      obtain ⟨j, rfl⟩ := (finCongr h').surjective j
      simp only [Function.comp_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · have hd : (Fin.cast h' (Fin.castAdd (p * 2) i)).divNat = Fin.castAdd p i.divNat :=
          Fin.ext (by simp only [Fin.coe_divNat, Fin.val_cast, Fin.val_castAdd])
        have hm : (Fin.cast h' (Fin.castAdd (p * 2) i)).modNat = i.modNat :=
          Fin.ext (by simp only [Fin.coe_modNat, Fin.val_cast, Fin.val_castAdd])
        rw [Fin.append_left, hv, hv, hd, hm, Function.comp_apply, Fin.cast_eq_self,
          Fin.append_left]
      · have hd : (Fin.cast h' (Fin.natAdd (m * 2) i)).divNat = Fin.natAdd m i.divNat :=
          Fin.ext (by simp only [Fin.coe_divNat, Fin.val_cast, Fin.val_natAdd]; omega)
        have hm : (Fin.cast h' (Fin.natAdd (m * 2) i)).modNat = i.modNat :=
          Fin.ext (by simp only [Fin.coe_modNat, Fin.val_cast, Fin.val_natAdd]; omega)
        rw [Fin.append_right, hv, hv, hd, hm, Function.comp_apply, Fin.cast_eq_self,
          Fin.append_right]
    have hblock : ∀ {𝕜 : Type} [CommRing 𝕜] {n m k : ℕ} (h : n + m = k)
        (A : Matrix (Fin n) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin m) 𝕜) (a : Fin n → 𝕜)
        (b : Fin m → 𝕜),
        Matrix.reindex (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
          (Matrix.fromBlocks A 0 0 B) *ᵥ (Fin.append a b ∘ Fin.cast h.symm) =
          Fin.append (A *ᵥ a) (B *ᵥ b) ∘ Fin.cast h.symm := by
      intro 𝕜 _ n m k h A B a b
      have hs : ∀ {p q : ℕ} (x : Fin p → 𝕜) (y : Fin q → 𝕜),
          Sum.elim x y ∘ finSumFinEquiv.symm = Fin.append x y := fun x y => by
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
          simp only [Function.comp_apply, finSumFinEquiv_symm_apply_castAdd,
            finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr, Fin.append_left,
            Fin.append_right]
      subst h
      rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, ← hs, ← hs]
      funext i
      simp only [Matrix.fromBlocks_mulVec, Function.comp_def, Equiv.trans_apply,
        Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, Fin.cast_eq_self,
        Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero, zero_add]
    { X := fun n => Y.X (n * 2)
      base := fun n => Y.base (n * 2)
      act := fun n A => Y.act (n * 2) (realifyHom n A)
      σ := fun n m k h y w =>
        Y.σ (n * 2) (m * 2) (k * 2) (by rw [← h, Nat.add_mul]) y
          (OnePoint.map (realifyVec m) w)
      act_one := fun n x => by rw [map_one]; exact Y.act_one _ x
      act_mul := fun n A B x => by rw [map_mul]; exact Y.act_mul _ _ _ x
      act_base := fun n A => Y.act_base _ _
      continuous_act := fun n => by
        have hcont : Continuous (realifyHom n) :=
          ((realifyMatrix n).toLinearMap.continuous_of_finiteDimensional.comp
            continuous_subtype_val).subtype_mk _
        exact (Y.continuous_act (n * 2)).comp (hcont.prodMap continuous_id)
      continuous_σ := fun n m k h =>
        (Y.continuous_σ (n * 2) (m * 2) (k * 2) (by rw [← h, Nat.add_mul])).comp'
          (continuous_fst.prodMk
            ((realifyVec m).toHomeomorph.onePointCongr.continuous.comp continuous_snd))
      σ_base := fun n m k h v => Y.σ_base _ _ _ _ _
      σ_infty := fun n m k h x => Y.σ_infty _ _ _ _ x
      σ_zero := fun n x => by
        have hv0 : (OnePoint.map (realifyVec 0) ((0 : Fin 0 → ℂ) : OnePoint (Fin 0 → ℂ)) :
            OnePoint (Fin (0 * 2) → ℝ)) = ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) :=
          congrArg OnePoint.some (funext fun i => (i : Fin 0).elim0)
        exact (congrArg (Y.σ (n * 2) 0 (n * 2) rfl x) hv0).trans (Y.σ_zero _ x)
      σ_assoc := fun n m p k l h₁ h₂ x a b => by
        have hcast : ∀ {n m m' k : ℕ} (e : m = m') (h : n + m = k) (h' : n + m' = k)
            (x : Y.X n) (v : Fin m → ℝ), Y.σ n m k h x (v : OnePoint (Fin m → ℝ)) =
              Y.σ n m' k h' x ((v ∘ Fin.cast e.symm : Fin m' → ℝ) : OnePoint (Fin m' → ℝ)) := by
          intro n m m' k e h h' x v
          subst e
          rfl
        change Y.σ (k * 2) (p * 2) (l * 2) _ (Y.σ (n * 2) (m * 2) (k * 2) _ x
          (realifyVec m a : OnePoint (Fin (m * 2) → ℝ))) (realifyVec p b : OnePoint _) =
          Y.σ (n * 2) ((m + p) * 2) (l * 2) _ x
            (realifyVec (m + p) (Fin.append a b) : OnePoint (Fin ((m + p) * 2) → ℝ))
        rw [Y.σ_assoc, hcast (Nat.add_mul m p 2).symm _ (by omega)]
        congr 2
        exact (happend rfl (Nat.add_mul m p 2).symm a b).symm
      σ_equivariant := fun n m k h A B C hC x v => by
        have hB : OnePoint.map (realifyVec m)
            (OnePoint.map ((B : Matrix (Fin m) (Fin m) ℂ) *ᵥ ·) v) =
            OnePoint.map ((realifyHom m B : Matrix (Fin (m * 2)) (Fin (m * 2)) ℝ) *ᵥ ·)
              (OnePoint.map (realifyVec m) v) := by
          induction v using OnePoint.rec with
          | infty => rfl
          | coe w => exact congrArg OnePoint.some (hmulVec _ w).symm
        rw [hB]
        refine Y.σ_equivariant (n * 2) (m * 2) (k * 2) _ _ _ _ ?_ x _
        have h' : n * 2 + m * 2 = k * 2 := by rw [← h, Nat.add_mul]
        change realifyMatrix k (C : Matrix (Fin k) (Fin k) ℂ) =
          Matrix.reindex (finSumFinEquiv.trans (finCongr h')) (finSumFinEquiv.trans (finCongr h'))
            (Matrix.fromBlocks (realifyMatrix n A) 0 0 (realifyMatrix m B))
        rw [hC]
        refine hext fun w => ?_
        have hw : w = Fin.append (fun i => w (Fin.cast h (Fin.castAdd m i)))
            (fun i => w (Fin.cast h (Fin.natAdd n i))) ∘ Fin.cast h.symm := by
          subst h
          exact (Fin.append_castAdd_natAdd).symm
        rw [hmulVec, hw, hblock, happend h h', happend h h', hblock, hmulVec, hmulVec] }
  map φ := ⟨fun n => φ.f (n * 2), fun n => φ.continuous_f _, fun n => φ.f_base _,
    fun n A x => φ.f_act _ _ _, fun n m k h x v => φ.f_σ _ _ _ _ _ _⟩

end OrthogonalSpectrum
