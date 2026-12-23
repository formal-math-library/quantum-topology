import Canon.KnotContact.DGA
import Canon.KnotContact.StableTameIsomorphism
import Canon.Lemmas.NgDGA.KnotDifferential
import Canon.Lemmas.NgDGA.StableTame

/-!
# The six families of generators of the modified knot DGA

Ng first defines the knot DGA of a braid on the generators `a i j` in degree `0`, `b i j`, `c i j`
in degree `1` and `d i j`, `e i` in degree `2`, and then an algebra on the six families of
`KnotContact.Generator`.  Here, in the signs of his later papers, the second is stable tame
isomorphic to the first: the generators `e i j` and `b i j` for `i ≠ j` cancel.

## Main results

* `Checks.ModifiedKnotAlgebra.modifiedGen`: the differential on the six families.
* `Checks.ModifiedKnotAlgebra.isStableTameIsomorphic_modifiedGen`: the isomorphism.
-/

open NgDGA Matrix KnotContact

namespace Checks.ModifiedKnotAlgebra

/-- The generators of the knot DGA of a braid: `a i j` of degree `0` for `i ≠ j`, `b i j` and
`c i j` of degree `1`, `d i j` and `e i` of degree `2`. -/
inductive SmallGenerator (ι : Type*) where
  /-- A cord, of degree `0`. -/
  | a (p : OffDiag ι)
  /-- A generator `b`, of degree `1`. -/
  | b (i j : ι)
  /-- A generator `c`, of degree `1`. -/
  | c (i j : ι)
  /-- A generator `d`, of degree `2`. -/
  | d (i j : ι)
  /-- A generator `e`, of degree `2`. -/
  | e (i : ι)

/-- The degrees of the generators of the knot DGA. -/
def SmallGenerator.degree {ι : Type*} : SmallGenerator ι → ℕ
  | .a _ => 0
  | .b _ _ => 1
  | .c _ _ => 1
  | .d _ _ => 2
  | .e _ => 2

instance {ι : Type*} [Finite ι] : Finite (SmallGenerator ι) :=
  Finite.of_injective
    (fun g : SmallGenerator ι => match g with
      | .a x => ((0 : Fin 5), x.1) | .b i j => (1, (i, j)) | .c i j => (2, (i, j))
      | .d i j => (3, (i, j)) | .e i => (4, (i, i)))
    (by intro g h; cases g <;> cases h' : h <;> simp [Subtype.ext_iff])

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The weight with the units `u i j` off the diagonal and `δ` on it in both cord matrices. -/
def singleWeight (u : ι → ι → Rˣ) (δ : R) : Weight R ι :=
  ⟨fun i j => u i j, fun i j => u i j, δ, δ⟩

/-- The cords in the knot DGA. -/
noncomputable def smallCord : CordAlg R ι →ₐ[R] FreeAlgebra R (SmallGenerator ι) :=
  FreeAlgebra.lift R fun p => FreeAlgebra.ι R (.a p)

/-- The matrix `A` of the knot DGA, for the weights of its entries. -/
noncomputable def smallA (W : Weight R ι) : Matrix ι ι (FreeAlgebra R (SmallGenerator ι)) :=
  W.mA.map smallCord

/-- The matrix `B` of the knot DGA. -/
noncomputable def smallB : Matrix ι ι (FreeAlgebra R (SmallGenerator ι)) :=
  fun i j => FreeAlgebra.ι R (.b i j)

/-- The matrix `C` of the knot DGA. -/
noncomputable def smallC : Matrix ι ι (FreeAlgebra R (SmallGenerator ι)) :=
  fun i j => FreeAlgebra.ι R (.c i j)

/-- The differential of the knot DGA on the generators. -/
noncomputable def smallGen (W : Weight R ι) (t : Twist R ι) :
    SmallGenerator ι → FreeAlgebra R (SmallGenerator ι)
  | .a _ => 0
  | .b i j => ((1 - t.L).map smallCord * smallA W : Matrix ι ι _) i j
  | .c i j => (smallA W * (1 - t.R').map smallCord : Matrix ι ι _) i j
  | .d i j => (smallB * (1 - t.R').map smallCord - (1 - t.L).map smallCord * smallC :
      Matrix ι ι _) i j
  | .e i => (smallB + t.L.map smallCord * smallC : Matrix ι ι _) i i

omit [DecidableEq ι] [Fintype ι] in
/-- The cords have degree `0`. -/
theorem smallCord_mem_homog (x : CordAlg R ι) :
    smallCord x ∈ homog R SmallGenerator.degree 0 := by
  induction x using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact algebraMap_mem_homog r
  | grade1 p =>
    rw [smallCord, FreeAlgebra.lift_ι_apply]
    exact ι_mem_homog SmallGenerator.degree (SmallGenerator.a p)
  | mul a b ha hb => rw [map_mul]; simpa using mul_mem_homog ha hb
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

omit [DecidableEq ι] [Fintype ι] in
/-- A matrix of cords has entries of degree `0` in the knot DGA. -/
theorem matHomog_smallCord (M : Matrix ι ι (CordAlg R ι)) :
    MatHomog SmallGenerator.degree 0 (M.map smallCord) :=
  fun i j => smallCord_mem_homog (M i j)

omit [DecidableEq ι] [Fintype ι] in
/-- The entries of `B` have degree `1`. -/
theorem matHomog_smallB :
    MatHomog SmallGenerator.degree 1 (smallB : Matrix ι ι (FreeAlgebra R (SmallGenerator ι))) :=
  fun i j => ι_mem_homog SmallGenerator.degree (SmallGenerator.b i j)

omit [DecidableEq ι] [Fintype ι] in
/-- The entries of `C` have degree `1`. -/
theorem matHomog_smallC :
    MatHomog SmallGenerator.degree 1 (smallC : Matrix ι ι (FreeAlgebra R (SmallGenerator ι))) :=
  fun i j => ι_mem_homog SmallGenerator.degree (SmallGenerator.c i j)

/-- The differential lowers the degree by one. -/
theorem smallGen_mem_homog (W : Weight R ι) (t : Twist R ι) (g : SmallGenerator ι) :
    smallGen W t g ∈ homog R SmallGenerator.degree (g.degree - 1) := by
  cases g with
  | a p => exact zero_mem _
  | b i j =>
    have h := (matHomog_smallCord (1 - t.L)).mul (matHomog_smallCord W.mA)
    rw [Nat.add_zero] at h
    simpa only [smallGen, SmallGenerator.degree, smallA, Nat.sub_self] using h i j
  | c i j =>
    have h := (matHomog_smallCord W.mA).mul (matHomog_smallCord (1 - t.R'))
    rw [Nat.add_zero] at h
    simpa only [smallGen, SmallGenerator.degree, smallA, Nat.sub_self] using h i j
  | d i j =>
    have h := matHomog_smallB.mul (matHomog_smallCord (1 - t.R'))
    have h' := (matHomog_smallCord (1 - t.L)).mul matHomog_smallC
    rw [Nat.add_zero] at h
    rw [Nat.zero_add] at h'
    simpa only [smallGen, SmallGenerator.degree] using (h.sub h') i j
  | e i =>
    have h := (matHomog_smallCord t.L).mul matHomog_smallC
    rw [Nat.zero_add] at h
    simpa only [smallGen, SmallGenerator.degree] using (matHomog_smallB.add h) i i

/-- The differential vanishes on the cords. -/
theorem signedDer_smallCord (W : Weight R ι) (t : Twist R ι) (x : CordAlg R ι) :
    signedDer SmallGenerator.degree (smallGen W t) (smallCord x) = 0 :=
  signedDer_eq_zero_of_mem_homog_zero
    (fun g hg => by cases g <;> simp_all [SmallGenerator.degree, smallGen]) (smallCord_mem_homog x)

/-- The differential of the knot DGA. -/
noncomputable abbrev smallDiff (W : Weight R ι) (t : Twist R ι) :
    FreeAlgebra R (SmallGenerator ι) →ₗ[R] FreeAlgebra R (SmallGenerator ι) :=
  signedDer SmallGenerator.degree (smallGen W t)

variable (W : Weight R ι) (t : Twist R ι)

/-- The differential commutes with multiplication from the left by a matrix of cords. -/
theorem map_smallCord_mul (M : Matrix ι ι (CordAlg R ι))
    (N : Matrix ι ι (FreeAlgebra R (SmallGenerator ι))) :
    (M.map smallCord * N).map (smallDiff W t) = M.map smallCord * N.map (smallDiff W t) := by
  rw [signedDer_matrix_mul (matHomog_smallCord M)]
  have : (M.map smallCord).map (smallDiff W t) = 0 := by
    ext i j
    simp [signedDer_smallCord]
  rw [this]
  simp

/-- The differential commutes with multiplication from the right by a matrix of cords. -/
theorem map_mul_smallCord {k : ℕ} {N : Matrix ι ι (FreeAlgebra R (SmallGenerator ι))}
    (hN : MatHomog SmallGenerator.degree k N) (M : Matrix ι ι (CordAlg R ι)) :
    (N * M.map smallCord).map (smallDiff W t) = N.map (smallDiff W t) * M.map smallCord := by
  rw [signedDer_matrix_mul hN]
  have : (M.map smallCord).map (smallDiff W t) = 0 := by
    ext i j
    simp [signedDer_smallCord]
  rw [this]
  simp

/-- The differential of `B` is `(1 - Φ^L) A`. -/
theorem map_smallB : smallB.map (smallDiff W t) = (1 - t.L).map smallCord * smallA W := by
  ext i j
  simp [smallB, smallGen]

/-- The differential of `C` is `A (1 - Φ^R)`. -/
theorem map_smallC : smallC.map (smallDiff W t) = smallA W * (1 - t.R').map smallCord := by
  ext i j
  simp [smallC, smallGen]

variable {W t}

/-- `A - φ(A)` in the knot DGA. -/
theorem smallA_sub (ht : t.IsValid W) :
    smallA W - t.L.map smallCord * smallA W * t.R'.map smallCord =
      smallA W - (W.mA.map t.φ).map smallCord := by
  rw [ht.mapA, Matrix.map_mul, Matrix.map_mul, smallA]

/-- The differential of the knot DGA squares to zero. -/
theorem signedDer_smallGen (ht : t.IsValid W) (g : SmallGenerator ι) :
    smallDiff W t (smallGen W t g) = 0 := by
  have hsub : ∀ M : Matrix ι ι (CordAlg R ι), (1 - M).map smallCord = 1 - M.map smallCord :=
    fun M => by rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
  cases g with
  | a p => simp [smallGen]
  | b i j =>
    have : ((1 - t.L).map smallCord * smallA W).map (smallDiff W t) = 0 := by
      rw [map_smallCord_mul, smallA]
      ext i j
      simp [Matrix.mul_apply, signedDer_smallCord]
    exact congrFun (congrFun this i) j
  | c i j =>
    have : (smallA W * (1 - t.R').map smallCord).map (smallDiff W t) = 0 := by
      rw [smallA, map_smallCord_mul]
      ext i j
      simp [Matrix.mul_apply, signedDer_smallCord]
    exact congrFun (congrFun this i) j
  | d i j =>
    have : (smallB * (1 - t.R').map smallCord - (1 - t.L).map smallCord * smallC).map
        (smallDiff W t) = 0 := by
      rw [Matrix.map_sub _ (map_sub _), map_mul_smallCord W t matHomog_smallB, map_smallCord_mul,
        map_smallB, map_smallC, Matrix.mul_assoc, sub_self]
    exact congrFun (congrFun this i) j
  | e i =>
    have : (smallB + t.L.map smallCord * smallC).map (smallDiff W t) =
        smallA W - (W.mA.map t.φ).map smallCord := by
      rw [Matrix.map_add _ (map_add _), map_smallCord_mul, map_smallB, map_smallC, ← smallA_sub ht,
        hsub, hsub]
      noncomm_ring
    refine (congrFun (congrFun this i) i).trans ?_
    simp [smallA, Weight.mA]

/-- The generators of the algebra of a twist are those of the knot DGA and the pairs `f i j`,
`b i j` for `i ≠ j`. -/
def splitEquiv (ι : Type*) [DecidableEq ι] :
    SmallGenerator ι ⊕ (OffDiag ι ⊕ OffDiag ι) ≃ Gen ι where
  toFun
    | .inl (.a p) => .a p
    | .inl (.b i j) => .c i j
    | .inl (.c i j) => .d i j
    | .inl (.d i j) => if i = j then .f i j else .e i j
    | .inl (.e i) => .e i i
    | .inr (.inl p) => .f p.1.1 p.1.2
    | .inr (.inr p) => .b p
  invFun
    | .a p => .inl (.a p)
    | .b p => .inr (.inr p)
    | .c i j => .inl (.b i j)
    | .d i j => .inl (.c i j)
    | .e i j => if i = j then .inl (.e i) else .inl (.d i j)
    | .f i j => if h : i = j then .inl (.d i j) else .inr (.inl ⟨(i, j), h⟩)
  left_inv x := by
    rcases x with (_ | _ | _ | ⟨i, j⟩ | _) | ⟨⟨i, j⟩, h⟩ | _
    case inl.d => by_cases h : i = j <;> simp [h]
    case inr.inl => simp_all
    all_goals simp
  right_inv x := by
    cases x with
    | e i j => by_cases h : i = j <;> simp [h]
    | f i j => by_cases h : i = j <;> simp [h]
    | _ => rfl

variable (u : ι → ι → Rˣ) (δ : R)

/-- The values of the chain map from the modified knot DGA to the knot DGA. -/
noncomputable def chainVal (t : Twist R ι) : Gen ι → FreeAlgebra R (SmallGenerator ι)
  | .a p => FreeAlgebra.ι R (.a p)
  | .b p => ((u p.1.1 p.1.2)⁻¹ : Rˣ).1 •
      (smallC + smallB * t.R'.map smallCord : Matrix ι ι _) p.1.1 p.1.2
  | .c i j => FreeAlgebra.ι R (.b i j)
  | .d i j => FreeAlgebra.ι R (.c i j)
  | .e i j => if i = j then -FreeAlgebra.ι R (.e i) else -FreeAlgebra.ι R (.d i j)
  | .f i j => if i = j then FreeAlgebra.ι R (.d i j) - FreeAlgebra.ι R (.e i) else 0

/-- The chain map from the modified knot DGA to the knot DGA. -/
noncomputable def chainMap (t : Twist R ι) :
    Alg R ι →ₐ[R] FreeAlgebra R (SmallGenerator ι) :=
  FreeAlgebra.lift R (chainVal u t)

/-- The chain map keeps the degrees of the generators. -/
theorem chainMap_mem_homog (t : Twist R ι) (g : Gen ι) :
    chainMap u t (FreeAlgebra.ι R g) ∈ homog R SmallGenerator.degree g.deg := by
  rw [chainMap, FreeAlgebra.lift_ι_apply]
  cases g with
  | a p => exact ι_mem_homog SmallGenerator.degree (SmallGenerator.a p)
  | b p =>
    have h := matHomog_smallB.mul (matHomog_smallCord t.R')
    rw [Nat.add_zero] at h
    exact Submodule.smul_mem _ _ ((matHomog_smallC.add h) _ _)
  | c i j => exact ι_mem_homog SmallGenerator.degree (SmallGenerator.b i j)
  | d i j => exact ι_mem_homog SmallGenerator.degree (SmallGenerator.c i j)
  | e i j =>
    rw [chainVal]
    split_ifs
    · exact neg_mem (ι_mem_homog SmallGenerator.degree (SmallGenerator.e i))
    · exact neg_mem (ι_mem_homog SmallGenerator.degree (SmallGenerator.d i j))
  | f i j =>
    rw [chainVal]
    split_ifs
    · exact sub_mem (ι_mem_homog SmallGenerator.degree (SmallGenerator.d i j))
        (ι_mem_homog SmallGenerator.degree (SmallGenerator.e i))
    · exact zero_mem _

/-- The chain map is the identity on the cords. -/
theorem chainMap_incl (t : Twist R ι) (x : CordAlg R ι) :
    chainMap u t (incl x) = smallCord x := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 p => simp [chainMap, smallCord, chainVal]
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

omit [Fintype ι] in
/-- Taking the matrix `1 - M` of cords to the knot DGA gives one minus the image of `M`. -/
theorem map_sub_one (M : Matrix ι ι (CordAlg R ι)) :
    (1 - M).map smallCord = 1 - M.map smallCord := by
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]

/-- The chain map commutes with the differentials. -/
theorem chainMap_dGen (ht : t.IsValid (singleWeight u δ)) (g : Gen ι) :
    chainMap u t (t.dGen (singleWeight u δ) g) =
      smallDiff (singleWeight u δ) t (chainMap u t (FreeAlgebra.ι R g)) := by
  have hincl : ∀ M : Matrix ι ι (CordAlg R ι), (M.map incl).map (chainMap u t) = M.map smallCord :=
    fun M => by ext i j; simp [chainMap_incl]
  have hA : (singleWeight u δ).gA.map (chainMap u t) = smallA (singleWeight u δ) := hincl _
  have hH : (singleWeight u δ).gH.map (chainMap u t) = smallA (singleWeight u δ) := hincl _
  have hC : gC.map (chainMap u t) = smallB := by
    ext i j; simp [gC, smallB, chainMap, chainVal]
  have hD : gD.map (chainMap u t) = smallC := by
    ext i j; simp [gD, smallC, chainMap, chainVal]
  have hB : ∀ i j, (singleWeight u δ).gB.map (chainMap u t) i j =
      if i = j then 0 else (smallC + smallB * t.R'.map smallCord : Matrix ι ι _) i j := by
    intro i j
    by_cases h : i = j <;>
      simp [Weight.gB, weighted, singleWeight, h, chainMap, chainVal, smul_smul]
  have hBH : ∀ i j, (singleWeight u δ).gBH.map (chainMap u t) i j =
      if i = j then 0 else (smallC + smallB * t.R'.map smallCord : Matrix ι ι _) i j := hB
  cases g with
  | a p => simp [Twist.dGen, chainMap, chainVal, smallGen]
  | b p =>
    have h : (smallC + smallB * t.R'.map smallCord).map (smallDiff (singleWeight u δ) t) =
        smallA (singleWeight u δ) - ((singleWeight u δ).mA.map t.φ).map smallCord := by
      rw [Matrix.map_add _ (map_add _), map_mul_smallCord _ t matHomog_smallB, map_smallB,
        map_smallC, ← smallA_sub ht, map_sub_one, map_sub_one]
      noncomm_ring
    have h' := congrFun (congrFun h p.1.1) p.1.2
    simp only [Matrix.map_apply, Matrix.sub_apply] at h'
    rw [Twist.dGen, chainMap_incl, map_sub]
    simp only [chainMap, FreeAlgebra.lift_ι_apply, chainVal, map_smul]
    rw [h']
    simp [smallA, Weight.mA, weighted_ne _ _ _ p.2, singleWeight, smul_sub, smul_smul]
  | c i j =>
    have h : ((singleWeight u δ).gH - t.L.map incl * (singleWeight u δ).gA).map (chainMap u t) =
        (1 - t.L).map smallCord * smallA (singleWeight u δ) := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, hincl, hA, hH, map_sub_one]
      noncomm_ring
    simpa [Twist.dGen, chainMap, chainVal, smallGen] using congrFun (congrFun h i) j
  | d i j =>
    have h : ((singleWeight u δ).gA - (singleWeight u δ).gH * t.R'.map incl).map (chainMap u t) =
        smallA (singleWeight u δ) * (1 - t.R').map smallCord := by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, hincl, hA, hH, map_sub_one]
      noncomm_ring
    simpa [Twist.dGen, chainMap, chainVal, smallGen] using congrFun (congrFun h i) j
  | e i j =>
    have h : chainMap u t (t.dGen (singleWeight u δ) (.e i j)) =
        (if i = j then 0 else (smallC + smallB * t.R'.map smallCord : Matrix ι ι _) i j) -
          smallB i j - (t.L.map smallCord * smallC : Matrix ι ι _) i j := by
      rw [← hBH, ← hC, ← hD, ← hincl, ← Matrix.map_mul, Twist.dGen]
      simp
    have hd : (smallB * (1 - t.R').map smallCord - (1 - t.L).map smallCord * smallC :
        Matrix ι ι _) i j = smallB i j - (smallB * t.R'.map smallCord : Matrix ι ι _) i j -
          smallC i j + (t.L.map smallCord * smallC : Matrix ι ι _) i j := by
      rw [map_sub_one, map_sub_one, mul_sub, sub_mul, mul_one, one_mul]
      simp only [Matrix.sub_apply]
      abel
    rw [h, chainMap, FreeAlgebra.lift_ι_apply, chainVal]
    by_cases hij : i = j
    · subst hij
      simp only [if_true, map_neg, smallDiff, signedDer_ι, smallGen, Matrix.add_apply]
      abel
    · simp only [hij, if_false, map_neg, smallDiff, signedDer_ι, smallGen, hd, Matrix.add_apply]
      abel
  | f i j =>
    have h : chainMap u t (t.dGen (singleWeight u δ) (.f i j)) =
        (if i = j then 0 else (smallC + smallB * t.R'.map smallCord : Matrix ι ι _) i j) -
          smallC i j - (smallB * t.R'.map smallCord : Matrix ι ι _) i j := by
      rw [← hB, ← hC, ← hD, ← hincl, ← Matrix.map_mul, Twist.dGen]
      simp
    have hd : (smallB * (1 - t.R').map smallCord - (1 - t.L).map smallCord * smallC :
        Matrix ι ι _) i j = smallB i j - (smallB * t.R'.map smallCord : Matrix ι ι _) i j -
          smallC i j + (t.L.map smallCord * smallC : Matrix ι ι _) i j := by
      rw [map_sub_one, map_sub_one, mul_sub, sub_mul, mul_one, one_mul]
      simp only [Matrix.sub_apply]
      abel
    rw [h, chainMap, FreeAlgebra.lift_ι_apply, chainVal]
    by_cases hij : i = j
    · subst hij
      simp only [if_true, map_sub, smallDiff, signedDer_ι, smallGen, hd, Matrix.add_apply]
      abel
    · simp only [hij, if_false, map_zero, Matrix.add_apply]
      abel

/-- The tame automorphism by which the chain map differs from the renaming of the kept
generators. -/
noncomputable def keptMap (R : Type*) [CommRing R] (ι : Type*) [DecidableEq ι] :
    FreeAlgebra R (SmallGenerator ι) →ₐ[R] FreeAlgebra R (SmallGenerator ι) :=
  FreeAlgebra.lift R fun
    | .d i j => if i = j then FreeAlgebra.ι R (.d i j) - FreeAlgebra.ι R (.e i)
        else -FreeAlgebra.ι R (.d i j)
    | .e i => -FreeAlgebra.ι R (.e i)
    | g => FreeAlgebra.ι R g

/-- The automorphism `keptMap` is tame. -/
theorem keptMap_mem_tame : keptMap R ι ∈ tame R SmallGenerator.degree := by
  refine mem_tame_of_triangular (fun | .d _ _ => 1 | _ => 0) (fun g => ?_) fun g => ?_
  · rw [keptMap, FreeAlgebra.lift_ι_apply]
    cases g with
    | d i j =>
      dsimp only
      split_ifs
      · exact sub_mem (ι_mem_homog SmallGenerator.degree (SmallGenerator.d i j))
          (ι_mem_homog SmallGenerator.degree (SmallGenerator.e i))
      · exact neg_mem (ι_mem_homog SmallGenerator.degree (SmallGenerator.d i j))
    | e i => exact neg_mem (ι_mem_homog SmallGenerator.degree (SmallGenerator.e i))
    | a p => exact ι_mem_homog SmallGenerator.degree (SmallGenerator.a p)
    | b i j => exact ι_mem_homog SmallGenerator.degree (SmallGenerator.b i j)
    | c i j => exact ι_mem_homog SmallGenerator.degree (SmallGenerator.c i j)
  · rw [keptMap, FreeAlgebra.lift_ι_apply]
    cases g with
    | d i j =>
      dsimp only
      split_ifs
      · refine ⟨1, ?_⟩
        simpa using neg_mem (ι_mem_below (R := R)
          (rank := fun | SmallGenerator.d _ _ => 1 | _ => 0) (x := SmallGenerator.e i) one_pos)
      · exact ⟨-1, by simp⟩
    | e i => exact ⟨-1, by simp⟩
    | a p => exact ⟨1, by simp⟩
    | b i j => exact ⟨1, by simp⟩
    | c i j => exact ⟨1, by simp⟩

omit [Fintype ι] in
/-- The degrees of the pairs of generators that the modified knot DGA adds. -/
theorem deg_splitEquiv (x : SmallGenerator ι ⊕ (OffDiag ι ⊕ OffDiag ι)) :
    (splitEquiv ι x).deg = stabDeg SmallGenerator.degree (fun _ => 1) x := by
  rcases x with (_ | _ | _ | ⟨i, j⟩ | _) | _ | _
  case inl.d => by_cases h : i = j <;> simp [splitEquiv, h, Gen.deg, stabDeg, SmallGenerator.degree]
  all_goals rfl

/-- **The modified algebra is stably equivalent to the knot DGA.** -/
theorem stableEquiv_smallGen (ht : t.IsValid (singleWeight u δ)) :
    StableEquiv Gen.deg (t.dGen (singleWeight u δ))
      SmallGenerator.degree (smallGen (singleWeight u δ) t) := by
  have hes : ∀ x, stabDeg SmallGenerator.degree (fun _ => 1) ((splitEquiv ι).symm x) = x.deg :=
    fun x => by rw [← deg_splitEquiv, Equiv.apply_symm_apply]
  have hd : ∀ g, g.deg = 0 → t.dGen (singleWeight u δ) g = 0 := fun g hg => by
    cases g <;> simp_all [Gen.deg, Twist.dGen]
  obtain ⟨F, hF, h⟩ := exists_tame_chain_of_cancellation
    (d := fun x => rename R (splitEquiv ι).symm (t.dGen (singleWeight u δ) (splitEquiv ι x)))
    (dZ := smallGen (singleWeight u δ) t) (degZ := SmallGenerator.degree)
    (k := fun _ : OffDiag ι => 1)
    (fun x => by
      rw [← deg_splitEquiv]
      exact rename_mem_homog hes (Twist.dGen_mem_homog _))
    (fun x => by
      rw [signedDer_rename hes (d := t.dGen (singleWeight u δ)) fun x => by
        rw [Equiv.apply_symm_apply]]
      have := Twist.diff_diff ht (FreeAlgebra.ι R (splitEquiv ι x))
      rw [Twist.diff, signedDer_ι] at this
      rw [this, map_zero])
    (fun x hx => by rw [hd _ ((deg_splitEquiv x).trans hx), map_zero])
    (smallGen_mem_homog _ t) (signedDer_smallGen ht)
    (fun g hg => by cases g <;> simp_all [SmallGenerator.degree, smallGen])
    ((chainMap u t).comp (rename R (splitEquiv ι)))
    (fun x => by
      rw [← deg_splitEquiv]
      simpa using chainMap_mem_homog u t (splitEquiv ι x))
    (fun x => by simpa using chainMap_dGen u δ ht (splitEquiv ι x))
    (fun p => by simp [splitEquiv, chainMap, chainVal, p.2])
    (keptMap R ι) keptMap_mem_tame
    (fun z => by
      cases z with
      | d i j => by_cases h : i = j <;> simp [splitEquiv, chainMap, chainVal, keptMap, h]
      | _ => simp [splitEquiv, chainMap, chainVal, keptMap])
    (fun _ => 0) (fun p => u p.1.1 p.1.2) fun p => by
      have hz : ∀ z : SmallGenerator ι, FreeAlgebra.ι R (Sum.inl z) ∈
          Algebra.adjoin R (FreeAlgebra.ι R '' {x : SmallGenerator ι ⊕ (OffDiag ι ⊕ OffDiag ι) |
            ∀ r, x = Sum.inr (Sum.inr r) → 0 < 0}) :=
        fun z => Algebra.subset_adjoin ⟨_, fun r hr => (Sum.inl_ne_inr hr).elim, rfl⟩
      have hincl : ∀ x : CordAlg R ι, rename R (splitEquiv ι).symm (incl x) ∈
          Algebra.adjoin R (FreeAlgebra.ι R ''
            {x | ∀ r : OffDiag ι, x = Sum.inr (Sum.inr r) → 0 < 0}) := fun x => by
        induction x using FreeAlgebra.induction with
        | grade0 r => simp
        | grade1 p => simpa [splitEquiv] using hz (.a p)
        | mul a b ha hb => rw [map_mul, map_mul]; exact mul_mem ha hb
        | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
      have h : rename R (splitEquiv ι).symm
          (t.dGen (singleWeight u δ) (splitEquiv ι (Sum.inr (Sum.inl p)))) -
            (u p.1.1 p.1.2 : R) • FreeAlgebra.ι R (Sum.inr (Sum.inr p)) =
          -FreeAlgebra.ι R (Sum.inl (.c p.1.1 p.1.2)) -
            ∑ k, FreeAlgebra.ι R (Sum.inl (.b p.1.1 k)) *
              rename R (splitEquiv ι).symm (incl (t.R' k p.1.2)) := by
        simp [splitEquiv, Twist.dGen, Weight.gB, weighted_ne _ _ _ p.2, singleWeight, gC, gD,
          Matrix.mul_apply]
        abel
      rw [h]
      exact sub_mem (neg_mem (hz _)) (sum_mem fun k _ => mul_mem (hz _) (hincl _))
  refine StableEquiv.of_chainEquiv_stab ((ChainEquiv.of_equiv (splitEquiv ι).symm (fun g => ?_)
    fun g => ?_).trans (ChainEquiv.of_tame hF h))
  · rw [← deg_splitEquiv, Equiv.apply_symm_apply]
  · rw [Equiv.apply_symm_apply]

section Word

variable (n : ℕ) (w : List (Fin (n - 1) × Bool))

/-- The differential of the modified knot DGA of a braid word on the six families of generators. -/
noncomputable def modifiedGen : Generator (Fin n) → FreeAlgebra R (Generator (Fin n)) :=
  let S := FreeAlgebra R (Generator (Fin n))
  let A : Matrix (Fin n) (Fin n) S := of fun i j =>
    if h : i = j then 2 else FreeAlgebra.ι R (.a ⟨(i, j), h⟩)
  let B : Matrix (Fin n) (Fin n) S := of fun i j =>
    if h : i = j then 0 else FreeAlgebra.ι R (.b ⟨(i, j), h⟩)
  let C : Matrix (Fin n) (Fin n) S := of fun i j => FreeAlgebra.ι R (.c i j)
  let D : Matrix (Fin n) (Fin n) S := of fun i j => FreeAlgebra.ι R (.d i j)
  let L : Matrix (Fin n) (Fin n) S := (leftMatrix R n w).map ofCord
  let L' : Matrix (Fin n) (Fin n) S := (rightMatrix R n w).map ofCord
  fun
  | .a _ => 0
  | .b p => FreeAlgebra.ι R (.a p) - ofCord (braidAction R n w (FreeAlgebra.ι R p))
  | .c i j => ((1 - L) * A) i j
  | .d i j => (A * (1 - L')) i j
  | .e i j => (B - D - C * L') i j
  | .f i j => (B - C - L * D) i j

/-- The twist of a braid word. -/
noncomputable def wordTwist : Twist R (Fin n) :=
  ⟨braidAction R n w, leftMatrix R n w, rightMatrix R n w⟩

/-- The twist of a braid word satisfies the identities that a knot DGA needs. -/
theorem wordTwist_isValid : (wordTwist n w : Twist R (Fin n)).IsValid (Weight.unit R (Fin n)) := by
  have h := braidTwist_isValid (1 : R) 1 1 1 (Braid.BraidGroup.mk n (FreeGroup.mk w))
  rw [braidTwist_mk] at h
  have hw : braidWeight (1 : R) 1 1 1 n = Weight.unit R (Fin n) := by
    simp [braidWeight, Weight.unit, one_add_one_eq_two]
  rwa [hw] at h

/-- The generators of the algebra of a twist, with the two families of degree `2` exchanged. -/
def generatorEquiv (ι : Type*) : Gen ι ≃ Generator ι where
  toFun
    | .a p => .a p
    | .b p => .b p
    | .c i j => .c i j
    | .d i j => .d i j
    | .e i j => .f i j
    | .f i j => .e i j
  invFun
    | .a p => .a p
    | .b p => .b p
    | .c i j => .c i j
    | .d i j => .d i j
    | .e i j => .f i j
    | .f i j => .e i j
  left_inv g := by cases g <;> rfl
  right_inv g := by cases g <;> rfl

/-- With the two families of degree `2` exchanged, the algebra of the twist of a braid word has the
differential of the modified knot DGA. -/
theorem chainEquiv_modifiedGen :
    ChainEquiv Gen.deg ((wordTwist n w : Twist R (Fin n)).dGen (Weight.unit R (Fin n)))
      Generator.degree (modifiedGen n w) := by
  refine ChainEquiv.of_equiv (generatorEquiv _) (fun g => by cases g <;> rfl) fun g => ?_
  set G : Alg R (Fin n) →ₐ[R] FreeAlgebra R (Generator (Fin n)) :=
    rename R (generatorEquiv _) with hG
  have hincl : ∀ x, G (incl x) = ofCord x := fun x => by
    induction x using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 p => simp [hG, ofCord, generatorEquiv]
    | mul a b ha hb => simp [ha, hb]
    | add a b ha hb => simp [ha, hb]
  have hM : ∀ M : Matrix (Fin n) (Fin n) (CordAlg R (Fin n)), (M.map incl).map G = M.map ofCord :=
    fun M => by ext i j; simp [hincl]
  have h2 : algebraMap R (FreeAlgebra R (Generator (Fin n))) 2 = 2 := map_ofNat _ 2
  have hA : (Weight.unit R (Fin n)).gA.map G = of fun i j =>
      if h : i = j then 2 else FreeAlgebra.ι R (.a ⟨(i, j), h⟩) := by
    ext i j
    by_cases h : i = j <;>
      simp [Weight.gA, Weight.mA, weighted, Weight.unit, h, h2, hG, generatorEquiv]
  have hB : (Weight.unit R (Fin n)).gB.map G = of fun i j =>
      if h : i = j then 0 else FreeAlgebra.ι R (.b ⟨(i, j), h⟩) := by
    ext i j
    by_cases h : i = j <;> simp [Weight.gB, weighted, Weight.unit, h, hG, generatorEquiv]
  have hC : gC.map G = of fun i j => FreeAlgebra.ι R (.c i j) := by
    ext i j; simp [gC, hG, generatorEquiv]
  have hD : gD.map G = of fun i j => FreeAlgebra.ι R (.d i j) := by
    ext i j; simp [gD, hG, generatorEquiv]
  have hH : (Weight.unit R (Fin n)).gH.map G = (Weight.unit R (Fin n)).gA.map G := rfl
  have hBH : (Weight.unit R (Fin n)).gBH.map G = (Weight.unit R (Fin n)).gB.map G := rfl
  cases g with
  | a p => simp [generatorEquiv, modifiedGen, Twist.dGen]
  | b p =>
    change _ = G (incl _)
    rw [hincl, map_sub]
    simp [generatorEquiv, modifiedGen, wordTwist, ofCord]
  | c i j =>
    change _ = (((Weight.unit R (Fin n)).gH - (wordTwist n w).L.map incl *
      (Weight.unit R (Fin n)).gA).map G) i j
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, hM, hH, hA]
    simp only [generatorEquiv, Equiv.coe_fn_mk, modifiedGen, wordTwist]
    rw [sub_mul, one_mul]
  | d i j =>
    change _ = (((Weight.unit R (Fin n)).gA - (Weight.unit R (Fin n)).gH *
      (wordTwist n w).R'.map incl).map G) i j
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, hM, hH, hA]
    simp only [generatorEquiv, Equiv.coe_fn_mk, modifiedGen, wordTwist]
    rw [mul_sub, mul_one]
  | e i j =>
    change _ = (((Weight.unit R (Fin n)).gBH - gC - (wordTwist n w).L.map incl * gD).map G) i j
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _), Matrix.map_mul, hM, hBH, hB, hC,
      hD]
    rfl
  | f i j =>
    change _ = (((Weight.unit R (Fin n)).gB - gD - gC * (wordTwist n w).R'.map incl).map G) i j
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_sub _ (map_sub _), Matrix.map_mul, hM, hB, hC,
      hD]
    rfl

/-- **The modified knot DGA of a braid word is stable tame isomorphic to its knot DGA.** -/
theorem isStableTameIsomorphic_modifiedGen :
    IsStableTameIsomorphic (R := R) Generator.degree (modifiedGen n w) SmallGenerator.degree
      (smallGen (Weight.unit R (Fin n)) (wordTwist n w)) :=
  ((chainEquiv_modifiedGen n w).symm.stableEquiv.trans
    (stableEquiv_smallGen 1 2 (wordTwist_isValid n w))).isStableTameIsomorphic

end Word

end Checks.ModifiedKnotAlgebra
