/-
The resolution of a contravariant dg functor by free ones.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.FreeContravariant
import Canon.Lemmas.ChainFactorization.DerivedExtension.Totalisation

/-!
# The standard resolution of a contravariant dg functor

The iterates of the free functor on a contravariant dg functor `B` form a semisimplicial object
augmented to `B`, with an extra degeneracy at each object.  Their totalisation is a contravariant
dg functor with a quasi-isomorphism to `B`.

* `ChainFactorization.DerivedExtension.freeLevel`, `freeFace`: the levels and the faces.
* `ChainFactorization.DerivedExtension.resolution`, `resolutionAugment`,
  `isHomologyIso_resolutionAugment`: the totalisation and the quasi-isomorphism to `B`.
-/

universe u v

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory
open scoped TensorProduct DirectSum Classical

namespace GComplex

variable {R : Type u} [CommRing R] (C : GComplex.{u, v} R) (k : ℤ)

theorem mem_deg_shift {n : ℤ} {x : C.carrier} (hx : x ∈ C.deg n) : x ∈ C.deg (n + k - k) := by
  rwa [add_sub_cancel_right]

/-- The parts of an element, with degrees raised by `k`. -/
def shiftParts : C.carrier →ₗ[R] ⨁ n, C.deg (n - k) :=
  (DirectSum.toModule R ℤ _ fun n => DirectSum.lof R ℤ (fun m => C.deg (m - k)) (n + k) ∘ₗ
    LinearMap.codRestrict (C.deg (n + k - k)) (C.deg n).subtype fun x => mem_deg_shift C k x.2) ∘ₗ
      C.parts

theorem shiftParts_of_mem {n : ℤ} {x : C.carrier} (hx : x ∈ C.deg (n - k)) :
    shiftParts C k x = DirectSum.lof R ℤ (fun m => C.deg (m - k)) n ⟨x, hx⟩ := by
  simp only [shiftParts, LinearMap.comp_apply, C.parts_of_mem hx, DirectSum.toModule_lof]
  have key : ∀ (m : ℤ) (h : x ∈ C.deg (m - k)), m = n →
      DirectSum.lof R ℤ (fun m => C.deg (m - k)) m ⟨x, h⟩ =
        DirectSum.lof R ℤ (fun m => C.deg (m - k)) n ⟨x, hx⟩ := by
    rintro m h rfl; rfl
  exact key _ _ (sub_add_cancel n k)

/-- The same complex with degrees raised by `k`. -/
@[reducible]
def shift : GComplex.{u, v} R where
  carrier := C.carrier
  deg n := C.deg (n - k)
  decomposition := decompositionOfLinearMap (shiftParts C k)
    (fun x => by
      revert x
      refine C.induction (by simp) (fun {n x} hx => ?_)
        (fun a b ha hb => by simp [map_add, ha, hb])
      rw [shiftParts_of_mem C k (mem_deg_shift C k hx), DirectSum.coeLinearMap_lof])
    fun n x => shiftParts_of_mem C k x.2
  d := C.d
  d_mem {n x} hx := by
    rw [show n - 1 - k = n - k - 1 by ring]
    exact C.d_mem hx
  d_d := C.d_d

end GComplex

variable {R : Type u} [CommRing R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] (B : ContravariantFunctor.{u, u, u, u} R A)

/-- The iterates of the free functor on `B`. -/
def freeLevel : ℕ → ContravariantFunctor.{u, u, u, u} R A
  | 0 => B
  | n + 1 => free (freeLevel n).toComplexFamily

/-- The faces between the iterates: the evaluation, applied at each depth. -/
def freeFace : ∀ k, Fin (k + 1) → ContravariantFunctor.Hom (freeLevel B (k + 1)) (freeLevel B k)
  | 0 => fun _ => freeCounit B
  | k + 1 => Fin.cases (freeCounit (freeLevel B (k + 1))) fun i => freeMapHom (freeFace k i)

/-- The zeroth face is the evaluation. -/
theorem freeFace_zero (k : ℕ) : freeFace B k 0 = freeCounit (freeLevel B k) := by
  cases k <;> rfl

/-- The later faces are the images of faces one level down. -/
theorem freeFace_succ (k : ℕ) (i : Fin (k + 1)) :
    freeFace B (k + 1) i.succ = freeMapHom (freeFace B k i) :=
  rfl

/-- The semisimplicial identities of the faces. -/
theorem freeFace_freeFace : ∀ (k : ℕ) {i j : Fin (k + 1)}, i ≤ j → ∀ (a : A) x,
    (freeFace B k i).app a ((freeFace B (k + 1) j.succ).app a x) =
      (freeFace B k j).app a ((freeFace B (k + 1) i.castSucc).app a x) := by
  intro k
  induction k with
  | zero =>
    intro i j _ a x
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, Fin.castSucc_zero, freeFace_succ,
      freeFace_zero B 1]
    exact LinearMap.congr_fun (free_hom_ext (freeLevel B 1).toComplexFamily
      (f := freeEvalApp (freeLevel B 0) a ∘ₗ freeMapApp (freeFace B 0 0).app a)
      (f' := (freeFace B 0 0).app a ∘ₗ freeEvalApp (freeLevel B 1) a) fun y p q m g _ _ => by
        simp [(freeFace B 0 0).app_act]) x
  | succ k ih =>
    intro i j hij a x
    induction i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, freeFace_succ, freeFace_zero, freeFace_zero]
      exact LinearMap.congr_fun (free_hom_ext (freeLevel B (k + 2)).toComplexFamily
        (f := freeEvalApp (freeLevel B (k + 1)) a ∘ₗ freeMapApp (freeFace B (k + 1) j).app a)
        (f' := (freeFace B (k + 1) j).app a ∘ₗ freeEvalApp (freeLevel B (k + 2)) a)
        fun y p q m g _ _ => by simp [(freeFace B (k + 1) j).app_act]) x
    | succ i =>
      induction j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        rw [Fin.castSucc_succ, freeFace_succ, freeFace_succ, freeFace_succ, freeFace_succ]
        exact LinearMap.congr_fun (free_hom_ext (freeLevel B (k + 2)).toComplexFamily
          (f := freeMapApp (freeFace B k i).app a ∘ₗ freeMapApp (freeFace B (k + 1) j.succ).app a)
          (f' := freeMapApp (freeFace B k j).app a ∘ₗ
            freeMapApp (freeFace B (k + 1) i.castSucc).app a) fun y p q m g _ _ => by
              simp only [LinearMap.comp_apply, freeMapApp_freeGen,
                ih (Fin.succ_le_succ_iff.1 hij)]) x

/-- The values of the iterates at one object, as a complex with faces. -/
@[reducible]
def resolutionFaces (a : A) : FaceComplex.{u, u} R where
  obj n := (freeLevel B (n + 1)).obj a
  d n := (freeLevel B (n + 1)).d a
  face n i := (freeFace B (n + 1) i).app a
  d_d n x := (freeLevel B (n + 1)).d_d x
  d_face n i x := ((freeFace B (n + 1) i).d_app x).symm
  face_face n _ _ h x := freeFace_freeFace B (n + 1) h a x

/-- The total complex at one object, the level counted in the degree. -/
@[reducible]
def resolutionGrading (a : A) : GComplex.{u, u} R :=
  GComplex.sum fun n : ℕ =>
    GComplex.shift (GComplex.ofFamily (freeLevel B (n + 1)).toComplexFamily a) n

/-- The inclusion of a level in the totalisation. -/
def resolutionLof (a : A) (n : ℕ) :
    (freeLevel B (n + 1)).obj a →ₗ[R] (resolutionFaces B a).Total :=
  DirectSum.lof R ℕ (fun m => (resolutionFaces B a).obj m) n

theorem lof_mem_resolution {a : A} {n : ℕ} {p q : ℤ} {x : (freeLevel B (n + 1)).obj a}
    (hx : x ∈ (freeLevel B (n + 1)).deg a p) (h : p + n = q) :
    resolutionLof B a n x ∈
      (resolutionGrading B a).deg q :=
  GComplex.lof_mem (fun n : ℕ =>
    GComplex.shift (GComplex.ofFamily (freeLevel B (n + 1)).toComplexFamily a) n)
      (show x ∈ (freeLevel B (n + 1)).deg a (q - n) by rwa [← h, add_sub_cancel_right])

/-- A submodule with the elements of degree `q` in each level contains all of degree `q`. -/
theorem resolution_deg_le {a : A} {q : ℤ} {S : Submodule R (resolutionFaces B a).Total}
    (h : ∀ (n : ℕ) (p : ℤ) (x : (freeLevel B (n + 1)).obj a),
      x ∈ (freeLevel B (n + 1)).deg a p → p + n = q →
        resolutionLof B a n x ∈ S) :
    (resolutionGrading B a).deg q ≤ S :=
  iSup_le fun n => Submodule.map_le_iff_le_comap.2 fun x hx => h n (q - n) x hx (by ring)

/-- The action on the totalisation, level by level. -/
def resolutionAct (a b : A) :
    (a ⟶ b) →ₗ[R] (resolutionFaces B b).Total →ₗ[R] (resolutionFaces B a).Total :=
  LinearMap.flip (DirectSum.toModule R ℕ ((a ⟶ b) →ₗ[R] (resolutionFaces B a).Total) fun n =>
    LinearMap.llcomp R (a ⟶ b) ((freeLevel B (n + 1)).obj a) (resolutionFaces B a).Total
      (resolutionLof B a n) ∘ₗ
        (freeLevel B (n + 1)).act.flip)

@[simp]
theorem resolutionAct_lof {a b : A} (φ : a ⟶ b) (n : ℕ) (x : (freeLevel B (n + 1)).obj b) :
    resolutionAct B a b φ (resolutionLof B b n x) =
      resolutionLof B a n
        ((freeLevel B (n + 1)).act φ x) := by
  simp [resolutionAct, resolutionLof]

theorem totalD_resolutionLof {a : A} (n : ℕ) (x : (freeLevel B (n + 1)).obj a) :
    (resolutionFaces B a).totalD (resolutionLof B a n x) =
      FaceComplex.sign R n • resolutionLof B a n ((freeLevel B (n + 1)).d a x) +
        (resolutionFaces B a).boundary n x :=
  (resolutionFaces B a).totalD_lof n x

theorem boundary_resolution_succ {a : A} (n : ℕ) (x : (freeLevel B (n + 2)).obj a) :
    (resolutionFaces B a).boundary (n + 1) x = resolutionLof B a n
      (∑ i : Fin (n + 2), FaceComplex.sign R (i : ℕ) • (freeFace B (n + 1) i).app a x) :=
  (resolutionFaces B a).boundary_succ n x

/-- The action commutes with the alternating sums of faces. -/
theorem boundary_act {a b : A} (φ : a ⟶ b) : ∀ (n : ℕ) (x : (freeLevel B (n + 1)).obj b),
    (resolutionFaces B a).boundary n ((freeLevel B (n + 1)).act φ x) =
      resolutionAct B a b φ ((resolutionFaces B b).boundary n x)
  | 0, x => by simp [FaceComplex.boundary]
  | n + 1, x => by
    rw [boundary_resolution_succ, boundary_resolution_succ, resolutionAct_lof, map_sum]
    simp [(freeFace B (n + 1) _).app_act]

theorem sign_eq_koszul (n : ℕ) : FaceComplex.sign R n = GComplex.koszul R (n : ℤ) := by
  rcases Nat.even_or_odd n with h | h
  · simp [FaceComplex.sign, GComplex.koszul, h.neg_one_pow,
      Int.negOnePow_even _ (Int.even_coe_nat n |>.2 h)]
  · simp [FaceComplex.sign, GComplex.koszul, h.neg_one_pow,
      Int.negOnePow_odd _ (Int.odd_coe_nat n |>.2 h)]

/-- The totalisation of the iterated free functors on `B`. -/
@[reducible]
def resolution : ContravariantFunctor.{u, u, u, u} R A where
  obj a := ModuleCat.of R (resolutionFaces B a).Total
  deg a := (resolutionGrading B a).deg
  decomposition a := (resolutionGrading B a).decomposition
  d a := (resolutionFaces B a).totalD
  d_mem {a q t} ht :=
    resolution_deg_le B (S := ((resolutionGrading B a).deg (q - 1)).comap
      (resolutionFaces B a).totalD) (fun n p x hx h => by
        rw [Submodule.mem_comap, totalD_resolutionLof]
        refine add_mem (Submodule.smul_mem _ _
          (lof_mem_resolution B ((freeLevel B (n + 1)).d_mem hx) (by rw [← h]; ring))) ?_
        rcases n with _ | n
        · simp [FaceComplex.boundary]
        · rw [boundary_resolution_succ]
          exact lof_mem_resolution B (sum_mem fun i _ => Submodule.smul_mem _ _
            ((freeFace B (n + 1) i).app_mem hx)) (by rw [← h]; push_cast; ring)) ht
  d_d {a} := (resolutionFaces B a).totalD_totalD
  act {a b} := resolutionAct B a b
  act_mem {a b r q φ t} hφ ht :=
    resolution_deg_le B (S := ((resolutionGrading B a).deg (r + q)).comap
      (resolutionAct B a b φ)) (fun n p x hx h => by
        rw [Submodule.mem_comap, resolutionAct_lof]
        exact lof_mem_resolution B ((freeLevel B (n + 1)).act_mem hφ hx) (by rw [← h]; ring)) ht
  d_act {a b q} φ t ht := by
    have key := resolution_deg_le B (S := LinearMap.ker
      ((resolutionFaces B a).totalD ∘ₗ resolutionAct B a b φ -
        (resolutionAct B a b φ ∘ₗ (resolutionFaces B b).totalD +
          GComplex.koszul R q • resolutionAct B a b (d a b φ)))) (fun n p x hx h => by
        simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.add_apply,
          LinearMap.comp_apply, LinearMap.smul_apply, resolutionAct_lof, totalD_resolutionLof,
          map_add, map_smul, (freeLevel B (n + 1)).d_act φ hx, Units.smul_def,
          ← Int.cast_smul_eq_zsmul R]
        rw [boundary_act B φ n x, ← h, GComplex.koszul_add, mul_smul, sign_eq_koszul]
        module) ht
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul R]
    exact sub_eq_zero.1 key
  act_id {a} t := LinearMap.congr_fun (DirectSum.linearMap_ext _ fun n => LinearMap.ext fun x => by
    show resolutionAct B _ _ _ (resolutionLof B _ n x) = _
    simp [(freeLevel B (n + 1)).act_id]
    rfl :
      resolutionAct B a a (𝟙 a) = LinearMap.id) t
  act_comp {a b c} φ ψ t := LinearMap.congr_fun
    (DirectSum.linearMap_ext _ fun n => LinearMap.ext fun x => by
      show resolutionAct B _ _ _ (resolutionLof B _ n x) =
        resolutionAct B a b φ (resolutionAct B b c ψ (resolutionLof B _ n x))
      simp [(freeLevel B (n + 1)).act_comp] :
      resolutionAct B a c (φ ≫ ψ) = resolutionAct B a b φ ∘ₗ resolutionAct B b c ψ) t

/-- The augmentation at one object. -/
def resolutionAugmentApp (a : A) : (resolutionFaces B a).Total →ₗ[R] B.obj a :=
  (resolutionFaces B a).augment ((freeCounit B).app a)

theorem resolutionAugmentApp_zero {a : A} (x : (freeLevel B 1).obj a) :
    resolutionAugmentApp B a (resolutionLof B a 0 x) = (freeCounit B).app a x :=
  (resolutionFaces B a).augment_lof_zero _ x

theorem resolutionAugmentApp_succ {a : A} (n : ℕ) (x : (freeLevel B (n + 2)).obj a) :
    resolutionAugmentApp B a (resolutionLof B a (n + 1) x) = 0 :=
  (resolutionFaces B a).augment_lof_succ ((freeCounit B).app a) n x

/-- The two composites of the evaluation with the first faces agree. -/
theorem freeCounit_freeFace (a : A) (x : (freeLevel B 2).obj a) :
    (freeCounit B).app a ((freeFace B 1 0).app a x) =
      (freeCounit B).app a ((freeFace B 1 1).app a x) :=
  (freeFace_freeFace B 0 (i := 0) (j := 0) le_rfl a x).symm

theorem resolutionAugmentApp_totalD {a : A} : ∀ (n : ℕ) (x : (freeLevel B (n + 1)).obj a),
    resolutionAugmentApp B a ((resolutionFaces B a).totalD (resolutionLof B a n x)) =
      B.d a (resolutionAugmentApp B a (resolutionLof B a n x))
  | 0, x => by
    rw [totalD_resolutionLof, map_add, map_smul, resolutionAugmentApp_zero,
      resolutionAugmentApp_zero]
    simp [FaceComplex.boundary, FaceComplex.sign]
    exact (freeCounit B).d_app x
  | 1, x => by
    rw [totalD_resolutionLof, boundary_resolution_succ, map_add, map_smul,
      resolutionAugmentApp_succ, resolutionAugmentApp_succ, resolutionAugmentApp_zero,
      Fin.sum_univ_two]
    simp [FaceComplex.sign]
    exact (((freeCounit B).app a).map_add _ _).trans ((congrArg₂ (· + ·)
      (freeCounit_freeFace B a x) (((freeCounit B).app a).map_neg _)).trans (add_neg_cancel _))
  | n + 2, x => by
    rw [totalD_resolutionLof, boundary_resolution_succ, map_add, map_smul,
      resolutionAugmentApp_succ, resolutionAugmentApp_succ, resolutionAugmentApp_succ]
    simp

/-- The augmentation of the totalisation. -/
def resolutionAugment : ContravariantFunctor.Hom (resolution B) B where
  app := resolutionAugmentApp B
  app_mem {a q t} ht :=
    resolution_deg_le B (S := (B.deg a q).comap (resolutionAugmentApp B a)) (fun n p x hx h => by
        rcases n with _ | n
        · rw [Submodule.mem_comap, resolutionAugmentApp_zero, ← h, Nat.cast_zero, add_zero]
          exact (freeCounit B).app_mem hx
        · rw [Submodule.mem_comap, resolutionAugmentApp_succ]
          exact zero_mem _) ht
  d_app {a} t := LinearMap.congr_fun (DirectSum.linearMap_ext _ fun n => LinearMap.ext fun x =>
    resolutionAugmentApp_totalD B n x :
      resolutionAugmentApp B a ∘ₗ (resolutionFaces B a).totalD =
        B.d a ∘ₗ resolutionAugmentApp B a) t
  app_act {a b} φ t := LinearMap.congr_fun (DirectSum.linearMap_ext _ fun n => LinearMap.ext fun x => by
    show resolutionAugmentApp B a (resolutionAct B a b φ (resolutionLof B b n x)) =
      B.act φ (resolutionAugmentApp B b (resolutionLof B b n x))
    rw [resolutionAct_lof]
    rcases n with _ | n
    · rw [resolutionAugmentApp_zero, resolutionAugmentApp_zero]
      exact (freeCounit B).app_act φ x
    · rw [resolutionAugmentApp_succ, resolutionAugmentApp_succ, map_zero] :
      resolutionAugmentApp B a ∘ₗ resolutionAct B a b φ =
        B.act φ ∘ₗ resolutionAugmentApp B b) t

/-- The augmentation is a quasi-isomorphism at every object. -/
theorem isHomologyIso_resolutionAugment (a : A) :
    IsHomologyIso ((resolution B).d a) (B.d a) ((resolutionAugment B).app a) := by
  refine (resolutionFaces B a).isHomologyIso_augment _ (B.d a) (fun x => (freeCounit B).d_app x)
    ?_ (freeSection B a) (freeEvalApp_freeSection B a) (freeD_freeSection B a)
    (fun n => freeSection (freeLevel B (n + 1)) a)
    (fun n x => freeD_freeSection (freeLevel B (n + 1)) a x) (fun n x => ?_) (fun x => ?_)
    fun n i x => ?_
  · intro x
    have h := freeFace_freeFace B 0 (i := 0) (j := 0) le_rfl a x
    exact h.symm
  · exact (congrArg (fun f : ContravariantFunctor.Hom _ _ => f.app a _)
      (freeFace_zero B (n + 1))).trans (freeEvalApp_freeSection (freeLevel B (n + 1)) a x)
  · exact freeMapApp_freeSection (freeLevel B 1) (freeFace B 0 0).app a x
  · exact freeMapApp_freeSection (freeLevel B (n + 2)) (freeFace B (n + 1) i).app a x

end ChainFactorization.DerivedExtension
