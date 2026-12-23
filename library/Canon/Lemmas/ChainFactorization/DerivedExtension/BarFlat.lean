/-
Flatness of the bar resolution.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.BarFunctor
import Canon.Lemmas.ChainFactorization.DerivedExtension.Universality

/-!
# The bar resolution is flat

In characteristic zero, with finitely many symmetries out of each object, every level of the bar
resolution is flat; the tensor product with the resolution is the totalisation of the tensor
products with the levels.

* `isFlat_barResolution`: the resolution is flat.
* `barFlatResolution`: the functorial flat resolution.
-/

universe u

noncomputable section

namespace ChainFactorization.DerivedExtension

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory GComplex
open scoped TensorProduct DirectSum Classical

variable {R : Type u} [Field R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A]
  (M : LeftModule.{u, u, u, u} R A) (P : ContravariantFunctor.{u, u, u, u} R A)

/-- The tensor products with the levels, as a complex with faces. -/
@[reducible]
def coendBarFaces : FaceComplex.{u, u} R where
  obj n := ModuleCat.of R (coendModule P (barLevel M (n + 1)))
  d n := coendD P (barLevel M (n + 1))
  face n i := coendMapRight P (barFace M (n + 1) i)
  d_d n x := (coendTensor P (barLevel M (n + 1))).d_d (a := PUnit.unit) x
  d_face n i x := coendD_coendMapRight P (barFace M (n + 1) i) x
  face_face n i j h x := LinearMap.congr_fun (coend_hom_ext
    (f := coendMapRight P (barFace M (n + 1) i) ∘ₗ coendMapRight P (barFace M (n + 1 + 1) j.succ))
    (g := coendMapRight P (barFace M (n + 1) j) ∘ₗ
      coendMapRight P (barFace M (n + 1 + 1) i.castSucc))
    fun a _ x _ y => by
      simp only [LinearMap.comp_apply, coendMapRight_coendClass, barFace_barFace M (n + 1) h]) x

/-- The inclusion of a level in the resolution. -/
def resolutionIn (n : ℕ) (b : A) :
    (barLevel M (n + 1)).obj b →ₗ[R] (barResolution M).obj b :=
  levelIn M b n

theorem resolutionIn_act {b b' : A} {r : ℤ} {ψ : b ⟶ b'} (hψ : ψ ∈ homDeg b b' r) (n : ℕ)
    (x : (barLevel M (n + 1)).obj b) :
    (barResolution M).act ψ (resolutionIn M n b x) =
      koszul R (n * r) • resolutionIn M n b' ((barLevel M (n + 1)).act ψ x) :=
  (totalAct_levelIn M hψ n x).trans (congrArg _ (levelAct_levelIn M ψ n x))

theorem resolutionIn_d_zero {b : A} (x : (barLevel M 1).obj b) :
    (barResolution M).d b (resolutionIn M 0 b x) =
      resolutionIn M 0 b ((barLevel M 1).d b x) := by
  refine (totalDiff_levelIn M 0 x).trans ?_
  rw [levelBoundary_zero, add_zero]
  simp only [FaceComplex.sign, pow_zero, one_smul]
  rfl

theorem resolutionIn_d_succ {b : A} (n : ℕ) (x : (barLevel M (n + 2)).obj b) :
    (barResolution M).d b (resolutionIn M (n + 1) b x) =
      koszul R (n + 1) • resolutionIn M (n + 1) b ((barLevel M (n + 2)).d b x) +
        resolutionIn M n b
          (∑ i : Fin (n + 2), FaceComplex.sign R (i : ℕ) • (barFace M (n + 1) i).app b x) := by
  refine (totalDiff_levelIn M (n + 1) x).trans ?_
  rw [levelBoundary_succ, sign_eq_koszul, Nat.cast_succ]
  rfl

/-- Maps out of the resolution that agree on each level agree. -/
theorem barResolution_ext {b : A} {T : Type*} [AddCommMonoid T] [Module R T]
    {F G : (barResolution M).obj b →ₗ[R] T}
    (h : ∀ n x, F (resolutionIn M n b x) = G (resolutionIn M n b x)) : F = G :=
  levelSum_ext M h

/-- The map out of the resolution with given values on the levels. -/
def resolutionDesc {b : A} {T : Type u} [AddCommGroup T] [Module R T]
    (F : ∀ n, (barLevel M (n + 1)).obj b →ₗ[R] T) : (barResolution M).obj b →ₗ[R] T :=
  levelDesc M F

theorem resolutionDesc_in {b : A} {T : Type u} [AddCommGroup T] [Module R T]
    (F : ∀ n, (barLevel M (n + 1)).obj b →ₗ[R] T) (n : ℕ) (x : (barLevel M (n + 1)).obj b) :
    resolutionDesc M F (resolutionIn M n b x) = F n x :=
  levelDesc_levelIn M F n x

/-- The inclusion of a level in the totalisation of the tensor products. -/
def coendLevelIn (n : ℕ) :
    coendModule P (barLevel M (n + 1)) →ₗ[R] (coendBarFaces M P).Total :=
  DirectSum.lof R ℕ (fun m => (coendBarFaces M P).obj m) n

/-- Maps out of the totalisation that agree on classes agree. -/
theorem coendBarFaces_ext {T : Type*} [AddCommMonoid T] [Module R T]
    {F G : (coendBarFaces M P).Total →ₗ[R] T}
    (h : ∀ (n : ℕ) (a : A) (q : ℤ) (x : P.obj a), x ∈ P.deg a q → ∀ y,
      F (coendLevelIn M P n (coendClass P (barLevel M (n + 1)) a x y)) =
        G (coendLevelIn M P n (coendClass P (barLevel M (n + 1)) a x y))) : F = G :=
  DirectSum.linearMap_ext _ fun n => coend_hom_ext (h n)

/-- The sign `(-1) ^ (n |x|)` on the value of a functor. -/
def levelSign (n : ℕ) (a : A) : P.obj a →ₗ[R] P.obj a :=
  (GComplex.ofFamily P.toComplexFamily a).scale fun q => koszul R (n * q)

omit [DGSymmetricMonoidalCategory R A] in
theorem levelSign_apply (n : ℕ) {a : A} {q : ℤ} {x : P.obj a} (hx : x ∈ P.deg a q) :
    levelSign P n a x = koszul R (n * q) • x :=
  scale_apply (GComplex.ofFamily P.toComplexFamily a) _ hx

/-- The signed class in a level. -/
def joinPair (n : ℕ) (a : A) :
    P.obj a →ₗ[R] (barLevel M (n + 1)).obj a →ₗ[R] coendModule P (barResolution M) :=
  ((coendClass P (barResolution M) a).compl₂ (resolutionIn M n a)).comp (levelSign P n a)

theorem joinPair_apply (n : ℕ) {a : A} {q : ℤ} {x : P.obj a} (hx : x ∈ P.deg a q)
    (y : (barLevel M (n + 1)).obj a) :
    joinPair M P n a x y =
      koszul R (n * q) • coendClass P (barResolution M) a x (resolutionIn M n a y) := by
  simp [joinPair, levelSign_apply P n hx]

theorem joinPair_balanced (n : ℕ) {a b : A} (φ : a ⟶ b) (x : P.obj b)
    (y : (barLevel M (n + 1)).obj a) :
    joinPair M P n a (P.act φ x) y = joinPair M P n b x ((barLevel M (n + 1)).act φ y) := by
  refine (GComplex.hom a b).induction (P := fun φ =>
    joinPair M P n a (P.act φ x) y = joinPair M P n b x ((barLevel M (n + 1)).act φ y))
    (by simp) (fun {r φ} hφ => ?_)
    (fun s s' h h' => by simp only [map_add, LinearMap.add_apply, h, h']) φ
  refine (GComplex.ofFamily P.toComplexFamily b).induction (P := fun x =>
    joinPair M P n a (P.act φ x) y = joinPair M P n b x ((barLevel M (n + 1)).act φ y))
    (by simp) (fun {q x} hx => ?_)
    (fun s s' h h' => by simp only [map_add, LinearMap.add_apply, h, h']) x
  rw [joinPair_apply M P n (P.act_mem hφ hx), joinPair_apply M P n hx, coendClass_act,
    resolutionIn_act M hφ, map_smul, smul_smul, ← koszul_add]
  congr 1
  exact koszul_congr ⟨n * r, by ring⟩

/-- From the totalisation of the tensor products to the tensor product with the resolution. -/
def coendBarJoin : (coendBarFaces M P).Total →ₗ[R] coendModule P (barResolution M) :=
  DirectSum.toModule R ℕ _ fun n =>
    coendDesc (joinPair M P n) fun φ x y => joinPair_balanced M P n φ x y

theorem coendBarJoin_lof (n : ℕ) {a : A} {q : ℤ} {x : P.obj a} (hx : x ∈ P.deg a q)
    (y : (barLevel M (n + 1)).obj a) :
    coendBarJoin M P (coendLevelIn M P n (coendClass P (barLevel M (n + 1)) a x y)) =
      koszul R (n * q) • coendClass P (barResolution M) a x (resolutionIn M n a y) := by
  refine (DirectSum.toModule_lof R (M := fun m => (coendBarFaces M P).obj m) n _).trans ?_
  exact (coendDesc_coendClass (joinPair M P n) (fun φ x y => joinPair_balanced M P n φ x y)
    a x y).trans (joinPair_apply M P n hx y)

/-- The class in the level of an element. -/
def splitPairing (a : A) :
    P.obj a →ₗ[R] (barResolution M).obj a →ₗ[R] (coendBarFaces M P).Total :=
  LinearMap.flip (resolutionDesc M (T := P.obj a →ₗ[R] (coendBarFaces M P).Total) fun n =>
    (((coendClass P (barLevel M (n + 1)) a).comp (levelSign P n a)).compr₂
      (coendLevelIn M P n)).flip)

theorem splitPairing_in (n : ℕ) {a : A} {q : ℤ} {x : P.obj a} (hx : x ∈ P.deg a q)
    (y : (barLevel M (n + 1)).obj a) :
    splitPairing M P a x (resolutionIn M n a y) = koszul R (n * q) •
      coendLevelIn M P n (coendClass P (barLevel M (n + 1)) a x y) := by
  rw [splitPairing, LinearMap.flip_apply, resolutionDesc_in]
  simp only [LinearMap.flip_apply, LinearMap.compr₂_apply, LinearMap.comp_apply,
    levelSign_apply P n hx, map_smul, LinearMap.smul_apply]

theorem splitPairing_balanced {a b : A} (φ : a ⟶ b) (x : P.obj b)
    (t : (barResolution M).obj a) :
    splitPairing M P a (P.act φ x) t = splitPairing M P b x ((barResolution M).act φ t) := by
  refine LinearMap.congr_fun (barResolution_ext M (F := splitPairing M P a (P.act φ x))
    (G := splitPairing M P b x ∘ₗ (barResolution M).act φ) fun n y => ?_) t
  rw [LinearMap.comp_apply]
  refine (GComplex.hom a b).induction (P := fun φ =>
    splitPairing M P a (P.act φ x) (resolutionIn M n a y) =
      splitPairing M P b x ((barResolution M).act φ (resolutionIn M n a y)))
    (by simp) (fun {r φ} hφ => ?_)
    (fun s s' h h' => by simp only [map_add, LinearMap.add_apply, h, h']) φ
  refine (GComplex.ofFamily P.toComplexFamily b).induction (P := fun x =>
    splitPairing M P a (P.act φ x) (resolutionIn M n a y) =
      splitPairing M P b x ((barResolution M).act φ (resolutionIn M n a y)))
    (by simp) (fun {q x} hx => ?_)
    (fun s s' h h' => by simp only [map_add, LinearMap.add_apply, h, h']) x
  rw [splitPairing_in M P n (P.act_mem hφ hx), resolutionIn_act M hφ, map_smul,
    splitPairing_in M P n hx, coendClass_act]
  simp only [← map_smul (coendLevelIn M P n)]
  rw [smul_smul, ← koszul_add, mul_add]

theorem bijective_coendBarJoin : Function.Bijective (coendBarJoin M P) := by
  let k := coendDesc (splitPairing M P) fun φ x t => splitPairing_balanced M P φ x t
  refine Function.bijective_iff_has_inverse.2 ⟨k, fun z => ?_, fun z => ?_⟩
  · refine LinearMap.congr_fun (coendBarFaces_ext M P (F := k ∘ₗ coendBarJoin M P)
      (G := LinearMap.id) fun n a q x hx y => ?_) z
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    rw [coendBarJoin_lof M P n hx, map_smul, coendDesc_coendClass, splitPairing_in M P n hx]
    simp only [← map_smul (coendLevelIn M P n)]
    rw [smul_smul, koszul_self, one_smul]
  · refine LinearMap.congr_fun (coend_hom_ext (f := coendBarJoin M P ∘ₗ k) (g := LinearMap.id)
      fun a q x hx t => ?_) z
    refine LinearMap.congr_fun (barResolution_ext M
      (F := coendBarJoin M P ∘ₗ k ∘ₗ coendClass P (barResolution M) a x)
      (G := coendClass P (barResolution M) a x) fun n y => ?_) t
    simp only [LinearMap.comp_apply]
    rw [coendDesc_coendClass, splitPairing_in M P n hx, map_smul, coendBarJoin_lof M P n hx,
      smul_smul, koszul_self, one_smul]

theorem coendBarJoin_totalD :
    coendBarJoin M P ∘ₗ (coendBarFaces M P).totalD =
      coendD P (barResolution M) ∘ₗ coendBarJoin M P := by
  refine coendBarFaces_ext M P fun n a q x hx y => ?_
  simp only [LinearMap.comp_apply]
  rw [coendBarJoin_lof M P n hx, map_smul, coendD_coendClass P (barResolution M) hx,
    show (coendBarFaces M P).totalD
        (coendLevelIn M P n (coendClass P (barLevel M (n + 1)) a x y)) =
      FaceComplex.sign R n • coendLevelIn M P n ((coendBarFaces M P).d n
          (coendClass P (barLevel M (n + 1)) a x y)) +
        (coendBarFaces M P).boundary n (coendClass P (barLevel M (n + 1)) a x y) from
      (coendBarFaces M P).totalD_lof n _,
    map_add, map_smul,
    show (coendBarFaces M P).d n (coendClass P (barLevel M (n + 1)) a x y) = _ from
      coendD_coendClass P (barLevel M (n + 1)) hx y]
  simp only [map_add, map_smul, negOnePow_smul (R := R)]
  rw [coendBarJoin_lof M P n (P.d_mem hx), coendBarJoin_lof M P n hx]
  rcases n with _ | n
  · rw [resolutionIn_d_zero]
    simp [FaceComplex.boundary, FaceComplex.sign, koszul]
  · rw [resolutionIn_d_succ, show (coendBarFaces M P).boundary (n + 1)
        (coendClass P (barLevel M (n + 2)) a x y) = coendLevelIn M P n
          (∑ i : Fin (n + 2), FaceComplex.sign R (i : ℕ) •
            coendMapRight P (barFace M (n + 1) i) (coendClass P (barLevel M (n + 2)) a x y)) from
        (coendBarFaces M P).boundary_succ n _]
    simp only [map_sum, map_smul, map_add, coendMapRight_coendClass, coendBarJoin_lof M P n hx,
      sign_eq_koszul, smul_add, smul_smul, Finset.smul_sum, ← koszul_add]
    push_cast
    rw [koszul_congr (R := R) (m := (↑n : ℤ) + 1 + (↑n + 1) * (q - 1)) (n := (↑n + 1) * q)
        ⟨0, by ring⟩,
      koszul_congr (R := R) (m := (↑n : ℤ) + 1 + (q + (↑n + 1) * q))
        (n := (↑n + 1) * q + (q + (↑n + 1))) ⟨0, by ring⟩, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact koszul_congr ⟨-q, by ring⟩

variable {M} [HasFiniteSymm R A] [CharZero R]

theorem isFlat_barLevel (n : ℕ) : IsFlat (barLevel M (n + 1)) :=
  isFlat_symmInduced (M := barLevel M n)

/-- **The bar resolution is flat.** -/
theorem isFlat_barResolution : IsFlat (barResolution M) := by
  intro P Q g hg
  let T : FaceComplex.Hom (coendBarFaces M P) (coendBarFaces M Q) :=
    { app := fun n => coendMap (barLevel M (n + 1)) g
      app_d := fun n z => (coendD_coendMap g z).symm
      app_face := fun n i z => LinearMap.congr_fun (coend_hom_ext
        (f := coendMap (barLevel M (n + 1)) g ∘ₗ coendMapRight P (barFace M (n + 1) i))
        (g := coendMapRight Q (barFace M (n + 1) i) ∘ₗ coendMap (barLevel M (n + 2)) g)
        fun a _ x _ y => by
          simp only [LinearMap.comp_apply, coendMapRight_coendClass, coendMap_coendClass]) z }
  have hT := FaceComplex.isHomologyIso_totalMap T fun n => isFlat_barLevel n P Q g hg
  have hsq : coendMap (barResolution M) g ∘ₗ coendBarJoin M P =
      coendBarJoin M Q ∘ₗ FaceComplex.totalMap T := by
    refine coendBarFaces_ext M P fun n a q x hx y => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, coendBarJoin_lof M P n hx, map_smul,
      coendMap_coendClass, show FaceComplex.totalMap T
          (coendLevelIn M P n (coendClass P (barLevel M (n + 1)) a x y)) =
        coendLevelIn M Q n (coendMap (barLevel M (n + 1)) g
          (coendClass P (barLevel M (n + 1)) a x y)) from FaceComplex.totalMap_lof T n _,
      coendMap_coendClass, coendBarJoin_lof M Q n (g.app_mem hx)]
  refine IsHomologyIso.of_comp_right (LinearMap.ext fun z => (coendD_coendMap g z).symm)
    (IsHomologyIso.of_bijective (coendBarJoin_totalD M P) (bijective_coendBarJoin M P)) ?_
  rw [hsq]
  exact hT.comp (IsHomologyIso.of_bijective (coendBarJoin_totalD M Q) (bijective_coendBarJoin M Q))

variable (R A) in
/-- **A functorial flat resolution.** -/
def barFlatResolution : FlatResolution R A where
  functor := barFunctor R A
  ε := barAugmentNatTrans R A
  quasiIso_ε := quasiIso_barAugment
  isFlat _ := isFlat_barResolution

end ChainFactorization.DerivedExtension
