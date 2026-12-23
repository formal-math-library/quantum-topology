/-
Induction of p-DG modules along morphisms of p-DG algebras.
-/
import Canon.Algebra.PDG.Restrict
import Canon.Lemmas.PDG.TensorDerivation
import Canon.Lemmas.PDG.TensorFiltration
import Canon.Lemmas.PDG.TensorHomotopy
import Canon.Lemmas.Soergel.Internal
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Induction of p-DG modules

For a morphism `φ : B → A` of p-DG algebras, which need not be unital, the tensor product
`A ⊗_B N` with a p-DG module `N` over `B` is the quotient of `A ⊗ N` by the relations
`a φ(b) ⊗ n = a ⊗ b n`; it is a p-DG module over `A` with the differential
`∂ (a ⊗ n) = ∂ a ⊗ n + a ⊗ ∂ n`.  The induction along `φ` is the left derived functor of this
tensor product.

## Main definitions

* `PDG.inductionTensor φ`: the functor `A ⊗_B -` on p-DG modules.
* `PDG.IsInduction φ F`: `F` is the induction along `φ`, the derived functor of `A ⊗_B -`.
-/

noncomputable section

open CategoryTheory TensorProduct

namespace PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ}
variable {A B : Alg k p δ} (φ : AlgHom B A)

namespace Mod

variable (N : Mod B)

/-- The relations `a φ(b) ⊗ n = a ⊗ b n` of the tensor product over `B`. -/
def inductionRel : Submodule A.carrier (A.carrier ⊗[k] N.carrier) :=
  Submodule.span A.carrier
    {x | ∃ a b n, x = (a * φ.toNonUnitalAlgHom b) ⊗ₜ[k] n - a ⊗ₜ[k] (b • n)}

/-- The differential `∂ ⊗ 1 + 1 ⊗ ∂` of `A ⊗ N`. -/
def inductionD : Module.End k (A.carrier ⊗[k] N.carrier) :=
  TensorProduct.map A.d LinearMap.id + TensorProduct.map LinearMap.id N.d

omit [Fact p.Prime] [CharP k p] in
/-- The differential on pure tensors. -/
theorem inductionD_tmul (a : A.carrier) (n : N.carrier) :
    N.inductionD (a ⊗ₜ[k] n) = A.d a ⊗ₜ[k] n + a ⊗ₜ[k] N.d n :=
  rfl

omit [Fact p.Prime] [CharP k p] in
/-- The Leibniz rule on `A ⊗ N`. -/
theorem inductionD_smul (a : A.carrier) (x : A.carrier ⊗[k] N.carrier) :
    N.inductionD (a • x) = A.d a • x + a • N.inductionD x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c n =>
    have hl : A.d (a * c) = A.d a * c + a * A.d c := A.isPDGAlgebra.leibniz a c
    simp only [smul_tmul', inductionD_tmul, smul_eq_mul, hl, add_tmul, smul_add]
    abel
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]; abel

omit [Fact p.Prime] [CharP k p] in
/-- The differential preserves the relations. -/
theorem inductionD_mem {x : A.carrier ⊗[k] N.carrier} (hx : x ∈ N.inductionRel φ) :
    N.inductionD x ∈ N.inductionRel φ := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, n, rfl⟩ := hx
    have hgen : ∀ a b n, (a * φ.toNonUnitalAlgHom b) ⊗ₜ[k] n - a ⊗ₜ[k] (b • n) ∈
        N.inductionRel φ := fun a b n => Submodule.subset_span ⟨a, b, n, rfl⟩
    have h : N.inductionD ((a * φ.toNonUnitalAlgHom b) ⊗ₜ[k] n - a ⊗ₜ[k] (b • n)) =
        ((A.d a * φ.toNonUnitalAlgHom b) ⊗ₜ[k] n - A.d a ⊗ₜ[k] (b • n)) +
          ((a * φ.toNonUnitalAlgHom (B.d b)) ⊗ₜ[k] n - a ⊗ₜ[k] (B.d b • n)) +
            ((a * φ.toNonUnitalAlgHom b) ⊗ₜ[k] N.d n - a ⊗ₜ[k] (b • N.d n)) := by
      have hl : ∀ a c, A.d (a * c) = A.d a * c + a * A.d c := A.isPDGAlgebra.leibniz
      simp only [map_sub, inductionD_tmul, hl, φ.map_d, N.leibniz, add_tmul, tmul_add]
      abel
    rw [h]
    exact add_mem (add_mem (hgen _ _ _) (hgen _ _ _)) (hgen _ _ _)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x h hx =>
    rw [inductionD_smul]
    exact add_mem (Submodule.smul_mem _ _ h) (Submodule.smul_mem _ _ hx)

omit [Fact p.Prime] [CharP k p] in
/-- The total grading of `A ⊗ N` is compatible with the action of `A`. -/
theorem smul_mem_tensorGrading {i j : ℤ} {a : A.carrier} {x : A.carrier ⊗[k] N.carrier}
    (ha : a ∈ A.grading i) (hx : x ∈ Submodule.tensorGrading A.grading N.grading j) :
    a • x ∈ Submodule.tensorGrading A.grading N.grading (i + j) := by
  refine Submodule.tensorGrading_induction
    (p := fun x => a • x ∈ Submodule.tensorGrading A.grading N.grading (i + j)) (by simp)
    (fun s t hst v hv w hw => ?_) (fun s t hs ht => by rw [smul_add]; exact add_mem hs ht)
    (fun c t ht => by rw [smul_comm]; exact Submodule.smul_mem _ c ht) hx
  rw [smul_tmul', smul_eq_mul, ← hst, ← add_assoc]
  exact Submodule.tmul_mem_tensorGrading (A.isPDGAlgebra.graded.mul_mem ha hv) hw

omit [Fact p.Prime] [CharP k p] in
/-- The relations are homogeneous. -/
theorem inductionRel_le_iSup :
    (N.inductionRel φ).restrictScalars k ≤ ⨆ i, Submodule.tensorGrading A.grading N.grading i ⊓
      (N.inductionRel φ).restrictScalars k := by
  set S := ⨆ i, Submodule.tensorGrading A.grading N.grading i ⊓
    (N.inductionRel φ).restrictScalars k with hS
  have hA := A.isPDGAlgebra.isInternal.submodule_iSup_eq_top
  have hgen : ∀ a b n, (a * φ.toNonUnitalAlgHom b) ⊗ₜ[k] n - a ⊗ₜ[k] (b • n) ∈ S := by
    intro a b n
    induction hA.symm ▸ Submodule.mem_top (x := a) using Submodule.iSup_induction' with
    | zero => simp
    | add x y _ _ hx hy =>
      rw [add_mul, add_tmul, add_tmul, add_sub_add_comm]
      exact add_mem hx hy
    | mem i a ha =>
      induction B.isPDGAlgebra.isInternal.submodule_iSup_eq_top.symm ▸
        Submodule.mem_top (x := b) using Submodule.iSup_induction' with
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add, mul_add, add_tmul, add_smul, tmul_add, add_sub_add_comm]
        exact add_mem hx hy
      | mem j b hb =>
        induction N.isInternal.submodule_iSup_eq_top.symm ▸
          Submodule.mem_top (x := n) using Submodule.iSup_induction' with
        | zero => simp
        | add x y _ _ hx hy =>
          rw [tmul_add, smul_add, tmul_add, add_sub_add_comm]
          exact add_mem hx hy
        | mem l n hn =>
          refine Submodule.mem_iSup_of_mem (i + j + l)
            ⟨sub_mem ?_ ?_, Submodule.subset_span ⟨a, b, n, rfl⟩⟩
          · exact Submodule.tmul_mem_tensorGrading
              (A.isPDGAlgebra.graded.mul_mem ha (φ.map_mem j b hb)) hn
          · rw [add_assoc]
            exact Submodule.tmul_mem_tensorGrading ha (N.smul_mem hb hn)
  intro x (hx : x ∈ N.inductionRel φ)
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨a, b, n, rfl⟩ := hx; exact hgen a b n
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x hrel hxS =>
    clear hrel
    induction hxS using Submodule.iSup_induction' with
    | zero => rw [smul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | mem j x hx =>
      induction hA.symm ▸ Submodule.mem_top (x := a) using Submodule.iSup_induction' with
      | zero => rw [zero_smul]; exact zero_mem _
      | add a c _ _ ha hc => rw [add_smul]; exact add_mem ha hc
      | mem i a ha =>
        exact Submodule.mem_iSup_of_mem (i + j)
          ⟨N.smul_mem_tensorGrading ha hx.1, Submodule.smul_mem _ a hx.2⟩

/-- The projection of `A ⊗ N` onto `A ⊗_B N`. -/
def inductionMk : A.carrier ⊗[k] N.carrier →ₗ[k] (A.carrier ⊗[k] N.carrier) ⧸ N.inductionRel φ :=
  (N.inductionRel φ).mkQ.restrictScalars k

omit [Fact p.Prime] [CharP k p] in
/-- The images of the pieces of the total grading are a grading. -/
theorem isInternal_inductionGrading : DirectSum.IsInternal fun i =>
    (Submodule.tensorGrading A.grading N.grading i).map (N.inductionMk φ) := by
  classical
  have hP := PComplex.isInternal_tensorGrading A.grading A.isPDGAlgebra.isInternal N.isInternal
  refine Soergel.Internal.isInternal_map _ hP _ (N.inductionRel φ).mkQ_surjective fun i v hv => ?_
  have hker : LinearMap.ker (N.inductionMk φ) = (N.inductionRel φ).restrictScalars k := by
    ext x
    exact Submodule.Quotient.mk_eq_zero _
  rw [hker] at hv ⊢
  have hS := N.inductionRel_le_iSup φ hv
  clear hv
  induction hS using Submodule.iSup_induction' with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mem j x hx =>
    rcases eq_or_ne i j with rfl | hij
    · rw [Soergel.Internal.proj_of_mem _ hP hx.1]
      exact hx.2
    · rw [Soergel.Internal.proj_of_mem_ne _ hP hij hx.1]
      exact zero_mem _

/-- The differential of `A ⊗_B N`. -/
def induceD : Module.End k ((A.carrier ⊗[k] N.carrier) ⧸ N.inductionRel φ) :=
  (Submodule.liftQ ((N.inductionRel φ).restrictScalars k) ((N.inductionMk φ).comp N.inductionD)
    fun _ hx => (Submodule.Quotient.mk_eq_zero _).2 (N.inductionD_mem φ hx)).comp
      (Submodule.Quotient.restrictScalarsEquiv k (N.inductionRel φ)).symm.toLinearMap

omit [Fact p.Prime] [CharP k p] in
/-- The differential of `A ⊗_B N` on classes. -/
theorem induceD_mk (x : A.carrier ⊗[k] N.carrier) :
    N.induceD φ (N.inductionMk φ x) = N.inductionMk φ (N.inductionD x) :=
  rfl

omit [Fact p.Prime] [CharP k p] in
/-- The iterates of the differential on classes. -/
theorem induceD_pow_mk (i : ℕ) (x : A.carrier ⊗[k] N.carrier) :
    (N.induceD φ ^ i) (N.inductionMk φ x) = N.inductionMk φ ((N.inductionD ^ i) x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih, induceD_mk,
      Module.End.mul_apply]

/-- The p-DG module `A ⊗_B N` over `A`. -/
def induce : Mod A where
  carrier := (A.carrier ⊗[k] N.carrier) ⧸ N.inductionRel φ
  grading i := (Submodule.tensorGrading A.grading N.grading i).map (N.inductionMk φ)
  d := N.induceD φ
  isInternal := N.isInternal_inductionGrading φ
  smul_mem i j a m ha hm := by
    obtain ⟨x, hx, rfl⟩ := hm
    exact ⟨a • x, N.smul_mem_tensorGrading ha hx, map_smul (N.inductionRel φ).mkQ a x⟩
  map_mem i m hm := by
    obtain ⟨x, hx, rfl⟩ := hm
    exact ⟨N.inductionD x,
      PComplex.tensorDifferential_mem A.grading A.isPDGAlgebra.map_mem N.map_mem hx, rfl⟩
  leibniz a m := by
    obtain ⟨x, rfl⟩ := (N.inductionRel φ).mkQ_surjective m
    exact (congrArg (N.inductionMk φ) (N.inductionD_smul a x)).trans
      ((map_add (N.inductionMk φ) _ _).trans (congrArg₂ (· + ·)
        (map_smul (N.inductionRel φ).mkQ _ x) (map_smul (N.inductionRel φ).mkQ _ _)))
  pow_eq_zero := LinearMap.ext fun m => by
    obtain ⟨x, rfl⟩ := (N.inductionRel φ).mkQ_surjective m
    refine (N.induceD_pow_mk φ p x).trans ?_
    rw [inductionD, PComplex.tensorDerivation_pow Fact.out (CharP.cast_eq_zero k p)
      A.isPDGAlgebra.pow_eq_zero N.pow_eq_zero, LinearMap.zero_apply, map_zero,
      LinearMap.zero_apply]

variable {N} {N' : Mod B}

/-- The map `1 ⊗ g` of the tensor products over `B` for a `B`-linear `g`. -/
def induceMap (g : N.carrier →ₗ[B.carrier] N'.carrier) :
    (N.induce φ).carrier →ₗ[A.carrier] (N'.induce φ).carrier :=
  (N.inductionRel φ).mapQ (N'.inductionRel φ)
    (AlgebraTensorModule.map LinearMap.id (g.restrictScalars k)) (by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨a, b, n, rfl⟩
      refine Submodule.subset_span ⟨a, b, g n, ?_⟩
      rw [map_sub, AlgebraTensorModule.map_tmul, AlgebraTensorModule.map_tmul]
      exact congrArg (fun y => _ - a ⊗ₜ[k] y) (g.map_smul b n))

omit [Fact p.Prime] [CharP k p] in
/-- A map of degree `c` tensored with the identity has degree `c`. -/
theorem lTensor_mem_tensorGrading {g : N.carrier →ₗ[k] N'.carrier} {c : ℤ}
    (hg : ∀ i, ∀ n ∈ N.grading i, g n ∈ N'.grading (i + c)) {i : ℤ}
    {x : A.carrier ⊗[k] N.carrier} (hx : x ∈ Submodule.tensorGrading A.grading N.grading i) :
    g.lTensor A.carrier x ∈ Submodule.tensorGrading A.grading N'.grading (i + c) := by
  refine Submodule.tensorGrading_induction
    (p := fun x => g.lTensor A.carrier x ∈ Submodule.tensorGrading A.grading N'.grading (i + c))
    (by simp) (fun s t hst v hv w hw => ?_)
    (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
    (fun r x hx => by rw [map_smul]; exact Submodule.smul_mem _ r hx) hx
  rw [LinearMap.lTensor_tmul, ← hst, add_assoc]
  exact Submodule.tmul_mem_tensorGrading hv (hg t w hw)

/-- The morphism `1 ⊗ f` of the tensor products over `B`. -/
def induceHom (f : N ⟶ N') : N.induce φ ⟶ N'.induce φ where
  toLinearMap := induceMap φ f.toLinearMap
  map_mem i m hm := by
    obtain ⟨x, hx, rfl⟩ := hm
    exact ⟨_, (add_zero i ▸ lTensor_mem_tensorGrading (g := f.toLinearMap.restrictScalars k)
      (c := 0) (fun j n hn => (add_zero j).symm ▸ f.map_mem j n hn) hx :), rfl⟩
  map_d m := by
    obtain ⟨x, rfl⟩ := (N.inductionRel φ).mkQ_surjective m
    refine congrArg (N'.inductionMk φ) ?_
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a n =>
      show (AlgebraTensorModule.map LinearMap.id (f.toLinearMap.restrictScalars k))
          (A.d a ⊗ₜ[k] n + a ⊗ₜ[k] N.d n) = N'.inductionD (a ⊗ₜ[k] f.toLinearMap n)
      rw [map_add, AlgebraTensorModule.map_tmul, AlgebraTensorModule.map_tmul, inductionD_tmul]
      exact congrArg (fun y => _ + a ⊗ₜ[k] y) (f.map_d n)
    | add x y hx hy =>
      simp only [Equiv.refl_symm, Equiv.refl_apply, map_add] at hx hy ⊢
      rw [hx, hy]

end Mod

/-- The functor `A ⊗_B -` from p-DG modules over `B` to p-DG modules over `A`, for a morphism
`φ : B → A`: the quotient of `A ⊗ N` by the relations `a φ(b) ⊗ n = a ⊗ b n`, with `A` acting on
the left, the total grading and the differential `∂ (a ⊗ n) = ∂ a ⊗ n + a ⊗ ∂ n`.

See more: khovanov-qi-approach-categorification-some p.21
See more: khovanov-qi-approach-categorification-some p.22
Convention: the tensor functor of p.21 for the bimodule `A` of p.22, on which `B` acts on the right by `φ`; when `φ` is not unital the relations with `b = 1` make this the tensor product with `A φ(1)`. -/
def inductionTensor : Mod B ⥤ Mod A where
  obj N := N.induce φ
  map f := Mod.induceHom φ f
  map_id N := Mod.Hom.ext <| LinearMap.ext fun m => by
    obtain ⟨x, rfl⟩ := (N.inductionRel φ).mkQ_surjective m
    exact congrArg (N.inductionMk φ)
      (LinearMap.congr_fun (AlgebraTensorModule.map_id (R := k) (A := A.carrier)) x)
  map_comp {N N' N''} f g := Mod.Hom.ext <| LinearMap.ext fun m => by
    obtain ⟨x, rfl⟩ := (N.inductionRel φ).mkQ_surjective m
    exact congrArg (N''.inductionMk φ) (LinearMap.congr_fun (AlgebraTensorModule.map_comp (R := k)
      (A := A.carrier) LinearMap.id LinearMap.id (g.toLinearMap.restrictScalars k)
      (f.toLinearMap.restrictScalars k)) x)

/-- The tensor product with a null-homotopic map is null-homotopic. -/
theorem IsNullHomotopic.induceMap {N N' : Mod B} {g : N.carrier →ₗ[B.carrier] N'.carrier}
    (hg : IsNullHomotopic B.carrier (M := N) (N := N') g) :
    IsNullHomotopic A.carrier (M := N.induce φ) (N := N'.induce φ) (Mod.induceMap φ g) := by
  obtain ⟨h, hdeg, hh⟩ := hg
  refine ⟨Mod.induceMap φ h, fun i m hm => ?_, fun m => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hm
    exact ⟨_, Mod.lTensor_mem_tensorGrading (c := -(((p : ℤ) - 1) * δ))
      (fun j n hn => (hdeg j n hn :)) hx, rfl⟩
  obtain ⟨x, rfl⟩ := (N.inductionRel φ).mkQ_surjective m
  have hS : g.restrictScalars k = ∑ i ∈ Finset.range p,
      (N'.d ^ (p - 1 - i)).comp ((h.restrictScalars k).comp (N.d ^ i)) := by
    refine LinearMap.ext fun n => (hh n).trans ?_
    rw [LinearMap.sum_apply, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [show p - 1 - (p - 1 - i) = i by have := Finset.mem_range.1 hi; omega]
    rfl
  have key := congrArg (fun T => N'.inductionMk φ (T x))
    ((congrArg (LinearMap.lTensor A.carrier) hS).trans (PComplex.sum_homotopy_tensor_left N.d N'.d
      A.d Fact.out (CharP.cast_eq_zero k p) (h.restrictScalars k)))
  refine key.trans ?_
  rw [LinearMap.sum_apply, map_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show p - 1 - (p - 1 - i) = i by have := Finset.mem_range.1 hi; omega]
  exact ((congrArg (fun y => (N'.induceD φ ^ i) (Mod.induceMap φ h y))
    (N.induceD_pow_mk φ (p - 1 - i) x)).trans (N'.induceD_pow_mk φ i _)).symm

/-- Tensoring over `B` respects homotopies, so it acts on homotopy categories. -/
def inductionTensorHomotopy : HomotopyCategory B ⥤ HomotopyCategory A :=
  CategoryTheory.Quotient.lift _ (inductionTensor φ ⋙ Quotient.functor (homotopic A))
    fun N N' f g h => CategoryTheory.Quotient.sound _ <| by
      obtain ⟨t, htdeg, ht⟩ := IsNullHomotopic.induceMap φ
        (g := f.toLinearMap - g.toLinearMap) (N := N) (N' := N')
        (by obtain ⟨s, hsdeg, hs⟩ := h; exact ⟨s, hsdeg, hs⟩)
      refine ⟨t, htdeg, fun m => Eq.trans ?_ (ht m)⟩
      obtain ⟨x, rfl⟩ := (N.inductionRel φ).mkQ_surjective m
      refine Eq.trans ?_ (congrArg (N'.inductionMk φ) (LinearMap.congr_fun
        (LinearMap.lTensor_sub (M := A.carrier) (f.toLinearMap.restrictScalars k)
          (g.toLinearMap.restrictScalars k)) x).symm)
      exact (map_sub (N'.inductionMk φ) _ _).symm

/-- The functor `F : D(B) → D(A)` is the induction `φ^*` along `φ`, the derived tensor product
`A ⊗^L_B -`: with some natural map to `A ⊗_B -` it is the left derived functor of that.

See more: khovanov-qi-approach-categorification-some p.22
See more: khovanov-qi-approach-categorification-some p.21
Convention: the derived tensor product is taken as the left derived functor of `A ⊗_B -`, which determines it up to isomorphism. -/
def IsInduction (F : (quasiIso B).Localization ⥤ DerivedCategory A) : Prop :=
  ∃ θ : (quasiIso B).Q ⋙ F ⟶ inductionTensorHomotopy φ ⋙ (quasiIso A).Q,
    F.IsLeftDerivedFunctor θ (quasiIso B)

end PDG
