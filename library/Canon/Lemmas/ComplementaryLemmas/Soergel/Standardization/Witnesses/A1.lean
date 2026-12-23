import Canon.RT.Witnesses.RepresentationTheory.Soergel.Diagrammatic.Karoubi

/-!
# The quasi-inverse of standardization for the Coxeter group `A₁`

For `A₁` over `ℚ` the localized diagrammatic category is a category of matrices over `K = ℚ(T)`
(`QA1.locA1`) and the standard one a category of scalars (`stdA1`). The functor that sends an
idempotent matrix to the sum of standard objects of its image is full and faithful, and it sends
reflection sequences, boxes, dashed caps and the inclusions of the summands of `B_x` to what the
source says: it is a `StandardizationInverse` (`standardizationInverse`).
-/

open CategoryTheory MonoidalCategory CategoryTheory.Idempotents
open CoxeterMatrix.Realization.GradedA1
open RT.Witnesses.RepresentationTheory.Soergel.Diagrammatic.Karoubi

noncomputable section

namespace ComplementaryLemmas.Standardization.A1

open GA1 QObj

/-- The polynomial ring of the realization. -/
abbrev R₁ : Type := SymmetricAlgebra ℚ (Module.Dual ℚ ℚ)

/-! ### The functor is full and faithful -/

instance : gFunctor.Faithful where
  map_injective {P Q f g} h := by
    have h' : ∀ c c', gMat f.f c c' = gMat g.f c c' := fun c c' ↦ by
      ext b a
      exact congrArg SObj.a (congrFun (congrFun h ⟨c, a⟩) ⟨c', b⟩)
    have key : ∀ k : P ⟶ Q, mv k.f = ∑ c', ∑ c, sS Q c' * gMat k.f c c' * sT P c := fun k ↦ by
      have h1 : mv k.f = (∑ c', sS Q c' * sT Q c') * mv k.f * (∑ c, sS P c * sT P c) := by
        rw [sum_sS_sT, sum_sS_sT, ← mv_comp, ← mv_comp, Karoubi.comp_p, Karoubi.p_comp]
      rw [h1, Matrix.sum_mul, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun c' _ ↦ ?_
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [gMat, Matrix.mul_assoc]
    refine Karoubi.hom_ext _ _ (QObj.hom_ext fun x y ↦ ?_)
    have := (key f).trans ((by simp only [h'] : _ = _).trans (key g).symm)
    exact congrFun (congrFun this x) y

instance : gFunctor.Full where
  map_surjective {P Q} A := by
    let M : ∀ c c' : ZMod 2, Matrix (Fin (spl Q c').r) (Fin (spl P c).r) K := fun c c' b a ↦
      SObj.a ((show gObj P ⟶ gObj Q from A) ⟨c, a⟩ ⟨c', b⟩)
    have hM : ∀ c c', c ≠ c' → M c c' = 0 := fun c c' h ↦ by
      ext b a
      refine SObj.a_supp _ fun hc ↦ h ?_
      have h1 := gObj_par P ⟨c, a⟩
      have h2 := gObj_par Q ⟨c', b⟩
      exact h1.symm.trans (hc.trans h2)
    let F : Matrix (Idx Q.X.n) (Idx P.X.n) K := ∑ c, sS Q c * M c c * sT P c
    have hF : ∀ x y, par x ≠ par y → F x y = 0 := fun x y h ↦ by
      change (∑ c, sS Q c * M c c * sT P c) x y = 0
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases hy : par y = c
      · rw [Matrix.mul_apply, Finset.sum_eq_zero fun b _ ↦ ?_, zero_mul]
        rw [sS_row Q c (fun hx ↦ h (hx.trans hy.symm)), zero_mul]
      · rw [sT_col P c hy, mul_zero]
    let f : P.X ⟶ Q.X := ofMat (X := P.X) (Y := Q.X) F hF
    have hf : mv f = F := rfl
    have hcomm : P.p ≫ f ≫ Q.p = f := by
      refine QObj.hom_ext fun x y ↦ ?_
      have : mv (P.p ≫ f ≫ Q.p) = F := by
        rw [mv_comp, mv_comp, hf]
        change mv Q.p * (∑ c, sS Q c * M c c * sT P c) * mv P.p = _
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Matrix.mul_assoc, Matrix.mul_assoc, sT_mv, Matrix.mul_assoc, ← Matrix.mul_assoc, mv_sS,
          ← Matrix.mul_assoc]
      exact congrFun (congrFun this x) y
    refine ⟨⟨f, hcomm⟩, Mat_.hom_ext _ _ fun i j ↦ SObj.hom_ext ?_⟩
    obtain ⟨c, a⟩ := i
    obtain ⟨c', b⟩ := j
    change gMat f c c' b a = M c c' b a
    refine congrFun (congrFun ?_ b) a
    rw [gMat, hf]
    change sT Q c' * (∑ d, sS Q d * M d d * sT P d) * sS P c = _
    rw [Matrix.mul_sum, Matrix.sum_mul]
    by_cases h : c = c'
    · subst h
      rw [Finset.sum_eq_single c]
      · rw [Matrix.mul_assoc, Matrix.mul_assoc, sT_sS, Matrix.mul_one, ← Matrix.mul_assoc, sT_sS,
          Matrix.one_mul]
      · intro d _ hd
        rw [Matrix.mul_assoc, Matrix.mul_assoc, sT_sS_ne P hd, Matrix.mul_zero, Matrix.mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · rw [hM c c' h]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      by_cases hd : d = c
      · subst hd
        rw [Matrix.mul_assoc (sS Q d), ← Matrix.mul_assoc (sT Q c'), sT_sS_ne Q (Ne.symm h),
          Matrix.zero_mul, Matrix.zero_mul]
      · rw [Matrix.mul_assoc, Matrix.mul_assoc, sT_sS_ne P hd, Matrix.mul_zero, Matrix.mul_zero]

/-! ### Coordinates -/

open scoped Classical in
/-- Coordinates on the image of the idempotent of a Karoubi object `P`, indexed by a formal direct
sum `N` of standard objects. -/
structure Frame (P : Karoubi QObj) (N : Mat_ SObj) where
  /-- The coordinate forms. -/
  u : Matrix N.ι (Idx P.X.n) K
  /-- The basis. -/
  w : Matrix (Idx P.X.n) N.ι K
  u_par : ∀ j x, ((N.X j).n : ZMod 2) ≠ par x → u j x = 0
  w_par : ∀ j x, ((N.X j).n : ZMod 2) ≠ par x → w x j = 0
  u_w : u * w = 1
  w_u : w * u = mv P.p

namespace Frame

variable {P Q : Karoubi QObj} {N N' : Mat_ SObj}

theorem u_sS (F : Frame P N) (c : ZMod 2) (j : N.ι) (a : Fin (spl P c).r)
    (h : c ≠ (N.X j).n) : (F.u * sS P c) j a = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : par x = c
  · rw [F.u_par j x fun h' ↦ h (hx.symm.trans h'.symm), zero_mul]
  · rw [sS_row P c hx, mul_zero]

theorem sT_w (F : Frame P N) (c : ZMod 2) (j : N.ι) (a : Fin (spl P c).r)
    (h : c ≠ (N.X j).n) : (sT P c * F.w) a j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : par x = c
  · rw [F.w_par j x fun h' ↦ h (hx.symm.trans h'.symm), mul_zero]
  · rw [sT_col P c hx, zero_mul]

/-- Coordinates on `P` identify `G(P)` with the formal direct sum. -/
def iso (F : Frame P N) : gFunctor.obj P ≅ N where
  hom := fun (i : (gObj P).ι) j ↦ SObj.mk' ((F.u * sS P i.1) j i.2) fun h ↦
    F.u_sS i.1 j i.2 fun h' ↦ h ((gObj_par P i).trans h')
  inv := fun j (i : (gObj P).ι) ↦ SObj.mk' ((sT P i.1 * F.w) i.2 j) fun h ↦
    F.sT_w i.1 j i.2 fun h' ↦ h (h'.symm.trans (gObj_par P i).symm)
  hom_inv_id := by
    refine Mat_.hom_ext _ _ fun i k ↦ SObj.hom_ext ?_
    obtain ⟨c, a⟩ := i
    obtain ⟨c', b⟩ := k
    have h1 : SObj.a ((𝟙 (gFunctor.obj P) : gObj P ⟶ gObj P) ⟨c, a⟩ ⟨c', b⟩) =
        (sT P c' * mv P.p * sS P c) b a :=
      congrArg (fun A : gObj P ⟶ gObj P ↦ SObj.a (A ⟨c, a⟩ ⟨c', b⟩)) (gMap_id P).symm
    refine (mat_comp_a (M := gObj P) (O := gObj P) _ _ _ _).trans (Eq.trans ?_ h1.symm)
    change ∑ j, (sT P c' * F.w) b j * (F.u * sS P c) j a = _
    rw [← Matrix.mul_apply, ← F.w_u]
    simp only [Matrix.mul_assoc]
  inv_hom_id := by
    classical
    refine Mat_.hom_ext _ _ fun j k ↦ SObj.hom_ext ?_
    refine (mat_comp_a (N := gObj P) _ _ _ _).trans (Eq.trans ?_ (mat_id_a N j k).symm)
    change ∑ i : (gObj P).ι, (F.u * sS P i.1) k i.2 * (sT P i.1 * F.w) i.2 j = _
    have h1 : F.u * mv P.p * F.w = 1 := by
      rw [← F.w_u, ← Matrix.mul_assoc, F.u_w, Matrix.one_mul, F.u_w]
    have h2 : F.u * mv P.p * F.w = ∑ c, F.u * sS P c * (sT P c * F.w) := by
      rw [← sum_sS_sT, Matrix.mul_sum, Matrix.sum_mul]
      simp only [Matrix.mul_assoc]
    have h3 := congrFun (congrFun (h2.symm.trans h1) k) j
    rw [Matrix.sum_apply, Matrix.one_apply] at h3
    refine (Fintype.sum_sigma _).trans (h3.trans ?_)
    by_cases h : j = k
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]

/-- The matrix of `f : P → Q` in coordinates. -/
def map (F : Frame P N) (F' : Frame Q N') (f : P ⟶ Q) : N ⟶ N' := fun i j ↦
  SObj.mk' ((F'.u * mv f.f * F.w) j i) fun h ↦ by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hx : ((N.X i).n : ZMod 2) = par x
    · by_cases hy : ((N'.X j).n : ZMod 2) = par y
      · rw [mv_apply, v_supp f.f fun h' ↦ h (hx.trans (h'.symm.trans hy.symm)), mul_zero, zero_mul]
      · rw [F'.u_par j y hy, zero_mul, zero_mul]
    · rw [F.w_par i x hx, mul_zero]

theorem map_iso (F : Frame P N) (F' : Frame Q N') (f : P ⟶ Q) :
    gFunctor.map f ≫ F'.iso.hom = F.iso.hom ≫ F.map F' f := by
  refine Mat_.hom_ext _ _ fun i k ↦ SObj.hom_ext ?_
  obtain ⟨c, a⟩ := i
  refine (mat_comp_a (M := gObj P) (N := gObj Q) _ _ _ _).trans
    (Eq.trans ?_ (mat_comp_a (M := gObj P) _ _ _ _).symm)
  change ∑ j : (gObj Q).ι, (F'.u * sS Q j.1) k j.2 * gMat f.f c j.1 j.2 a =
    ∑ j, (F'.u * mv f.f * F.w) k j * (F.u * sS P c) j a
  have h1 : ∑ c', F'.u * sS Q c' * gMat f.f c c' = F'.u * mv f.f * F.w * (F.u * sS P c) := by
    have h2 : mv f.f * mv P.p = mv f.f := by rw [← mv_comp, Karoubi.p_comp]
    have h3 : mv Q.p * mv f.f = mv f.f := by rw [← mv_comp, Karoubi.comp_p]
    have h4 : F'.u * mv f.f * F.w * (F.u * sS P c) = F'.u * (mv f.f * mv P.p) * sS P c := by
      rw [← F.w_u]
      simp only [Matrix.mul_assoc]
    have h5 : ∑ c', F'.u * sS Q c' * gMat f.f c c' = F'.u * (mv Q.p * mv f.f) * sS P c := by
      rw [← sum_sS_sT, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
      simp only [gMat, Matrix.mul_assoc]
    rw [h4, h5, h2, h3]
  rw [← Matrix.mul_apply, ← h1, Matrix.sum_apply]
  exact Fintype.sum_sigma _

/-- Coordinates given by one matrix entry for each summand, when `p` is the projection onto these. -/
def ofEntries (pos : N.ι → Idx P.X.n) (a : N.ι → K) (hpos : Function.Injective pos)
    (ha : ∀ j, a j ≠ 0) (hpar : ∀ j, ((N.X j).n : ZMod 2) = par (pos j))
    (hp : ∀ x y, v P.p x y = ∑ j, if x = pos j ∧ y = pos j then 1 else 0) : Frame P N where
  u := .of fun j x ↦ if x = pos j then a j else 0
  w := .of fun x j ↦ if x = pos j then (a j)⁻¹ else 0
  u_par j x h := if_neg fun h' ↦ h ((hpar j).trans (congrArg par h').symm)
  w_par j x h := if_neg fun h' ↦ h ((hpar j).trans (congrArg par h').symm)
  u_w := by
    classical
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases h : i = j
    · rw [if_pos (congrArg pos h), if_pos h, h, mul_inv_cancel₀ (ha j)]
    · rw [if_neg fun h' ↦ h (hpos h'), if_neg h, mul_zero]
  w_u := by
    ext x y
    rw [Matrix.mul_apply, mv_apply, hp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.of_apply]
    by_cases h : x = pos j <;> by_cases h' : y = pos j <;>
      simp only [h, h', and_self, and_true, and_false, if_true, if_false, mul_zero, zero_mul,
        inv_mul_cancel₀ (ha j)]

theorem map_ofEntries {pos : N.ι → Idx P.X.n} {a : N.ι → K} {hpos ha hpar hp}
    {pos' : N'.ι → Idx Q.X.n} {a' : N'.ι → K} {hpos' ha' hpar' hp'} (f : P ⟶ Q) (i : N.ι) (j : N'.ι) :
    SObj.a ((ofEntries pos a hpos ha hpar hp).map (ofEntries pos' a' hpos' ha' hpar' hp') f i j) =
      a' j * v f.f (pos' j) (pos i) * (a i)⁻¹ := by
  change ((Matrix.of fun j x ↦ if x = pos' j then a' j else 0) * mv f.f *
    Matrix.of fun x j ↦ if x = pos j then (a j)⁻¹ else 0 : Matrix N'.ι N.ι K) j i = _
  simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, mv_apply]

end Frame

/-! ### Reflection sequences -/

open CoxeterMatrix.Realization.LocalizedDiagrammaticCategory

theorem par_top (n : ℕ) : par (fun _ : Fin n ↦ true) = n := by
  simp [par]

theorem αK_ne_zero : αK ≠ 0 := left_ne_zero_of_mul_eq_one αK_mul_αKi

theorem αKi_ne_zero : αKi ≠ 0 := right_ne_zero_of_mul_eq_one αK_mul_αKi

theorem liftK_inverse (s : Fin 1) : liftK (Ring.inverse (algebraMap R₁ (FractionRing R₁)
    (SymmetricAlgebra.ι ℚ _ (realA1.root s)))) = αKi := by
  have h : liftK (algebraMap R₁ (FractionRing R₁) (SymmetricAlgebra.ι ℚ _ (realA1.root s))) = αK := by
    rw [liftK_algebraMap, φK_root']
  have h0 : algebraMap R₁ (FractionRing R₁) (SymmetricAlgebra.ι ℚ _ (realA1.root s)) ≠ 0 := by
    intro h'
    rw [h', map_zero] at h
    exact αK_ne_zero h.symm
  rw [Ring.inverse_eq_inv', map_inv₀, h, inv_eq_of_mul_eq_one_right αK_mul_αKi]

theorem comp_unit_v {X Y : QObj} (A : X ⟶ 𝟙_ QObj) (B : 𝟙_ QObj ⟶ Y) (f : Idx Y.n) (e : Idx X.n) :
    v (A ≫ B) f e = v B f (fun i ↦ i.elim0) * v A (fun i ↦ i.elim0) e :=
  QA1.sum_idx0' fun g ↦ v B f g * v A g e

theorem idem_v (s : Fin 1) (f e : Idx 1) :
    v (QA1.locA1.idem s true) f e = if f 0 = true ∧ e 0 = true then 1 else 0 := by
  have h1 : v (QA1.locA1.idem s true) f e = v (𝟙 QA1.objB) f e -
      v (QA1.endDotM ≫ QA1.boxMat (liftK (Ring.inverse (algebraMap R₁ (FractionRing R₁)
        (SymmetricAlgebra.ι ℚ _ (realA1.root s))))) ≫ QA1.startDotM) f e := rfl
  rw [h1, liftK_inverse, id_v, comp_unit_v, comp_unit_v, QA1.boxMat_v]
  obtain ⟨b, rfl⟩ := QA1.cases_idx1 f
  obtain ⟨c, rfl⟩ := QA1.cases_idx1 e
  cases b <;> cases c <;>
    simp [QA1.startDotM, QA1.endDotM, αK_mul_αKi, par, funext_iff]

theorem reflectionObject_p_v (y : List (Fin 1)) (f e : Idx (QA1.locA1.reflectionObject y).X.n) :
    v (QA1.locA1.reflectionObject y).p f e =
      if f = (fun _ ↦ true) ∧ e = (fun _ ↦ true) then 1 else 0 := by
  induction y with
  | nil =>
    have hf : f = (fun _ ↦ true) ∧ e = (fun _ ↦ true) := ⟨idx_zero rfl f _, idx_zero rfl e _⟩
    rw [if_pos hf]
    exact (id_v (𝟙_ QObj) f e).trans (if_pos (idx_zero rfl f e))
  | cons s y ih =>
    have h1 : v (QA1.locA1.reflectionObject (s :: y)).p f e =
        v (QA1.locA1.idem s true) (lft f) (lft e) * twQ (par (lft e))
          (v (QA1.locA1.reflectionObject y).p (rgt f) (rgt e)) := rfl
    rw [h1, idem_v, ih]
    have h2 : ∀ g : Idx (QA1.locA1.reflectionObject (s :: y)).X.n, g = (fun _ ↦ true) ↔
        lft g 0 = true ∧ rgt g = fun _ ↦ true := fun g ↦
      (eq_iff_lft_rgt (m := 1) g _).trans (and_congr ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by
        rw [Subsingleton.elim i 0, h]; rfl⟩ Iff.rfl)
    simp only [h2]
    by_cases a₁ : lft f 0 = true <;> by_cases a₂ : lft e 0 = true <;>
      by_cases a₃ : rgt f = (fun _ ↦ true) <;> by_cases a₄ : rgt e = (fun _ ↦ true) <;>
      simp only [a₁, a₂, a₃, a₄, and_self, and_true, and_false, Bool.false_eq_true, if_true,
        if_false, map_one, map_zero, mul_zero, mul_one]

theorem reflectionObject_n (y : List (Fin 1)) : (QA1.locA1.reflectionObject y).X.n = y.length := by
  induction y with
  | nil => rfl
  | cons s y ih => exact (congrArg (1 + ·) ih).trans (Nat.add_comm _ _)

theorem stdWord_n (y : List (Fin 1)) : (stdA1.word y).n = y.length := by
  induction y with
  | nil => rfl
  | cons s y ih => exact (congrArg (1 + ·) ih).trans (Nat.add_comm _ _)

/-- The scalars by which the coordinate of `Q_y` is scaled, so that the caps of `D_Q` go to those of
`D^std`. -/
def scal (n : ℕ) : K := (-(αKi ^ 2)) ^ (n / 2)

theorem scal_ne_zero (n : ℕ) : scal n ≠ 0 :=
  pow_ne_zero _ (neg_ne_zero.2 (pow_ne_zero _ αKi_ne_zero))

theorem scal_add_two (n : ℕ) : scal (n + 2) = -(αKi ^ 2) * scal n := by
  rw [scal, scal, Nat.add_div_right n two_pos, pow_succ, mul_comm]

/-- The coordinate on the reflection sequence `Q_y`. -/
def reflectionFrame (y : List (Fin 1)) :
    Frame (QA1.locA1.reflectionObject y) ((Mat_.embedding SObj).obj (stdA1.word y)) :=
  .ofEntries (fun _ _ ↦ true) (fun _ ↦ scal y.length) (fun i j _ ↦ Subsingleton.elim (α := PUnit) i j)
    (fun _ ↦ scal_ne_zero _)
    (fun _ ↦ by
      change ((stdA1.word y).n : ZMod 2) = _
      rw [par_top, reflectionObject_n, stdWord_n])
    fun f e ↦ (reflectionObject_p_v y f e).trans
      (Fintype.sum_unique (ι := PUnit) fun _ ↦ ite (f = (fun _ ↦ true) ∧ e = fun _ ↦ true) (1 : K) 0).symm

theorem eqToHom_comp_top {X Y Z : QObj} (h : X = Y) (A : Y ⟶ Z) (f : Idx Z.n) :
    v (eqToHom h ≫ A) f (fun _ ↦ true) = v A f fun _ ↦ true := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

theorem comp_eqToHom_top {X Y Z : QObj} (A : X ⟶ Y) (h : Y = Z) (e : Idx X.n) :
    v (A ≫ eqToHom h) (fun _ ↦ true) e = v A (fun _ ↦ true) e := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

theorem p_comp_top {y : List (Fin 1)} {Y : QObj} (A : (QA1.locA1.reflectionObject y).X ⟶ Y)
    (f : Idx Y.n) : v ((QA1.locA1.reflectionObject y).p ≫ A) f (fun _ ↦ true) =
      v A f fun _ ↦ true := by
  rw [comp_v, Finset.sum_eq_single fun _ ↦ true]
  · rw [reflectionObject_p_v, if_pos ⟨rfl, rfl⟩, mul_one]
  · intro g _ hg
    rw [reflectionObject_p_v, if_neg fun h ↦ hg h.1, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

theorem comp_p_top {y : List (Fin 1)} {X : QObj} (A : X ⟶ (QA1.locA1.reflectionObject y).X)
    (e : Idx X.n) : v (A ≫ (QA1.locA1.reflectionObject y).p) (fun _ ↦ true) e =
      v A (fun _ ↦ true) e := by
  rw [comp_v, Finset.sum_eq_single fun _ ↦ true]
  · rw [reflectionObject_p_v, if_pos ⟨rfl, rfl⟩, one_mul]
  · intro g _ hg
    rw [reflectionObject_p_v, if_neg fun h ↦ hg h.2, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- A dashed map goes to the map of `D^std` with the same entry, up to the scaling. -/
theorem sends_iff {y z : List (Fin 1)} (φ : QA1.locA1.word y ⟶ QA1.locA1.word z)
    (ψ : stdA1.word y ⟶ stdA1.word z)
    (h : scal z.length * v φ (fun _ ↦ true) (fun _ ↦ true) = SObj.a ψ * scal y.length) :
    Sends gFunctor (fun y ↦ (reflectionFrame y).iso) φ ψ := by
  refine ((reflectionFrame y).map_iso (reflectionFrame z) _).trans (congrArg _ ?_)
  refine Mat_.hom_ext _ _ fun i j ↦ SObj.hom_ext ?_
  refine (Frame.map_ofEntries _ i j).trans ?_
  have h1 : v (dashed QA1.locA1 φ).f (fun _ ↦ true) (fun _ ↦ true) =
      v φ (fun _ ↦ true) (fun _ ↦ true) := by
    refine (p_comp_top _ _).trans ((eqToHom_comp_top _ _ _).trans ?_)
    rw [← Category.assoc]
    exact (comp_p_top _ _).trans (comp_eqToHom_top _ _ _)
  rw [h1, h]
  exact mul_inv_cancel_right₀ (scal_ne_zero _) _

open CoxeterMatrix.StandardGraphs

theorem wordOf_append (x y : List (Fin 1)) : wordOf QA1.locA1.gens.obj (x ++ y) =
    wordOf QA1.locA1.gens.obj x ⊗ wordOf QA1.locA1.gens.obj y := by
  induction x with
  | nil => exact QObj.ext (Nat.zero_add _).symm
  | cons s x ih => exact (congrArg (QA1.objB ⊗ ·) ih).trans (QObj.ext (Nat.add_assoc _ _ _).symm)

theorem wordAppendOf_eq (x y : List (Fin 1)) :
    wordAppendOf QA1.locA1.gens.obj x y = eqToIso (wordOf_append x y) := by
  refine Iso.ext ?_
  induction x with
  | nil => rfl
  | cons s x ih =>
    change QA1.objB ◁ (wordAppendOf QA1.locA1.gens.obj x y).hom ≫ (α_ _ _ _).inv = _
    rw [ih, associator_inv_eq, whiskerLeft_eq, eqToIso.hom, tensorHomM_id_eqToHom, eqToHom_trans]
    rfl

theorem wordOf_n (x : List (Fin 1)) : (wordOf QA1.locA1.gens.obj x).n = x.length := by
  induction x with
  | nil => rfl
  | cons s y ih => exact (congrArg (1 + ·) ih).trans (Nat.add_comm _ _)

theorem whiskerLeft_top (X : QObj) {Y Z : QObj} (A : Y ⟶ Z) :
    v (X ◁ A) (fun _ ↦ true) (fun _ ↦ true) = twQ X.n (v A (fun _ ↦ true) fun _ ↦ true) := by
  change v (𝟙 X) (fun _ ↦ true) (fun _ ↦ true) * twQ (par fun _ : Fin X.n ↦ true)
    (v A (fun _ ↦ true) fun _ ↦ true) = _
  rw [id_v, if_pos rfl, one_mul, par_top]

theorem whiskerRight_top {Y Z : QObj} (A : Y ⟶ Z) (X : QObj) :
    v (A ▷ X) (fun _ ↦ true) (fun _ ↦ true) = v A (fun _ ↦ true) fun _ ↦ true := by
  change v A (fun _ ↦ true) (fun _ ↦ true) * twQ (par fun _ : Fin Y.n ↦ true)
    (v (𝟙 X) (fun _ ↦ true) fun _ ↦ true) = _
  rw [id_v, if_pos rfl, map_one, mul_one]

theorem ctxOf_top (a b : List (Fin 1)) {y z : List (Fin 1)}
    (g : wordOf QA1.locA1.gens.obj y ⟶ wordOf QA1.locA1.gens.obj z) :
    v (ctxOf QA1.locA1.gens.obj a b g) (fun _ ↦ true) (fun _ ↦ true) =
      twQ a.length (v g (fun _ ↦ true) fun _ ↦ true) := by
  rw [ctxOf, wordAppendOf_eq, wordAppendOf_eq, wordAppendOf_eq, wordAppendOf_eq]
  simp only [eqToIso.hom, eqToIso.inv]
  refine (eqToHom_comp_top _ _ _).trans ((comp_eqToHom_top _ _ _).trans ?_)
  refine (whiskerRight_top _ _).trans ((eqToHom_comp_top _ _ _).trans ((comp_eqToHom_top _ _ _).trans ?_))
  rw [whiskerLeft_top, wordOf_n]

theorem a_ctxOf (a b : List (Fin 1)) {y z : List (Fin 1)}
    (g : wordOf stdA1.obj y ⟶ wordOf stdA1.obj z) :
    SObj.a (ctxOf stdA1.obj a b g) = twQ a.length (SObj.a g) := by
  have h1 : ∀ x y : List (Fin 1), SObj.a (wordAppendOf stdA1.obj x y).hom = 1 := fun x y ↦ by
    induction x with
    | nil => exact SObj.leftUnitor_inv_a _
    | cons s x ih =>
      change SObj.a (stdA1.obj s ◁ (wordAppendOf stdA1.obj x y).hom ≫ (α_ _ _ _).inv) = 1
      rw [SObj.comp_a, SObj.whiskerLeft_a, ih, map_one, SObj.associator_inv_a, one_mul]
  have h2 : ∀ x y : List (Fin 1), SObj.a (wordAppendOf stdA1.obj x y).inv = 1 := fun x y ↦ by
    have := congrArg SObj.a (wordAppendOf stdA1.obj x y).hom_inv_id
    rwa [SObj.comp_a, h1, mul_one, SObj.id_a] at this
  have h3 : (wordOf stdA1.obj a).n = a.length := stdWord_n a
  simp only [ctxOf, SObj.comp_a, SObj.whiskerLeft_a, SObj.whiskerRight_a, h1, h2, h3, one_mul, mul_one]

theorem cap_top (s : Fin 1) :
    v (cap QA1.locA1 s) (fun _ ↦ true) (fun _ ↦ true) = -(αKi ^ 2) := by
  have h1 : v (cap QA1.locA1 s) (fun _ ↦ true) (fun _ ↦ true) =
      v (eqToHom (QObj.ext rfl : (QA1.objB ⊗ QA1.objB ⊗ 𝟙_ QObj : QObj) = QA1.objB ⊗ QA1.objB) ≫
        QA1.mergeM ≫ QA1.endDotM ≫ QA1.boxMat (liftK (Ring.inverse (algebraMap R₁ (FractionRing R₁)
          (SymmetricAlgebra.ι ℚ _ (realA1.root s)))))) (fun _ ↦ true) (fun _ ↦ true) := by
    refine congrArg (fun A : (QA1.objB ⊗ QA1.objB ⊗ 𝟙_ QObj : QObj) ⟶ 𝟙_ QObj ↦
      v A (fun _ ↦ true) fun _ ↦ true) ?_
    refine congrArg (· ≫ _) ?_
    exact tensorHomM_id_eqToHom QA1.objB (QObj.ext rfl : (QA1.objB ⊗ 𝟙_ QObj : QObj) = QA1.objB)
  rw [h1, eqToHom_comp_top, liftK_inverse, comp_v]
  refine (sum_idx1Q _).trans ?_
  rw [comp_unit_v, comp_unit_v, QA1.boxMat_v]
  have h2 : par (fun _ : Fin (1 + 1) ↦ true) = 0 := (par_top _).trans (by decide)
  simp [QA1.endDotM, QA1.mergeM, h2, pow_two]

/-! ### Normal sequences -/

/-- The place of the summand `x^e` among the coordinates of `B_x`. -/
def pos : ∀ x : List (Fin 1), (Fin x.length → Bool) → Idx (QA1.locA1.word x).n
  | [], _ => fun i ↦ i.elim0
  | _ :: x, e => (Fin.append (fun _ : Fin 1 ↦ e ⟨0, Nat.succ_pos _⟩) (pos x fun i ↦ e i.succ) :)

theorem lft_pos (s : Fin 1) (x : List (Fin 1)) (e : Fin (s :: x).length → Bool) :
    lft (m := 1) (n := (QA1.locA1.word x).n) (pos (s :: x) e) = fun _ ↦ e ⟨0, Nat.succ_pos _⟩ :=
  lft_append _ _

theorem rgt_pos (s : Fin 1) (x : List (Fin 1)) (e : Fin (s :: x).length → Bool) :
    rgt (m := 1) (n := (QA1.locA1.word x).n) (pos (s :: x) e) = pos x fun i ↦ e i.succ :=
  rgt_append _ _

theorem eq_pos_cons (s : Fin 1) (x : List (Fin 1)) (e : Fin (s :: x).length → Bool)
    (g : Idx (QA1.locA1.word (s :: x)).n) : g = pos (s :: x) e ↔
      lft (m := 1) (n := (QA1.locA1.word x).n) g = (fun _ ↦ e ⟨0, Nat.succ_pos _⟩) ∧
        rgt (m := 1) (n := (QA1.locA1.word x).n) g = pos x fun i ↦ e i.succ := by
  rw [← lft_pos s x e, ← rgt_pos s x e]
  exact eq_iff_lft_rgt _ _

theorem pos_bijective (x : List (Fin 1)) : Function.Bijective (pos x) := by
  induction x with
  | nil => exact ⟨fun _ _ _ ↦ funext fun i ↦ i.elim0, fun g ↦ ⟨fun i ↦ i.elim0, idx_zero rfl _ _⟩⟩
  | cons s x ih =>
    constructor
    · intro e e' h
      have h1 := (eq_pos_cons s x e' _).1 h
      rw [lft_pos, rgt_pos] at h1
      funext i
      exact Fin.cases (congrFun h1.1 0) (fun j ↦ congrFun (ih.1 h1.2) j) i
    · intro g
      obtain ⟨e, he⟩ := ih.2 (rgt (m := 1) (n := (QA1.locA1.word x).n) g)
      refine ⟨Fin.cons (lft (m := 1) (n := (QA1.locA1.word x).n) g 0) e, ((eq_pos_cons s x _ g).2
        ⟨funext fun i ↦ ?_, he.symm⟩).symm⟩
      exact congrArg (lft (m := 1) g) (Subsingleton.elim i 0)

theorem par_pos (x : List (Fin 1)) (e : Fin x.length → Bool) :
    par (pos x e) = (subword x e).length := by
  induction x with
  | nil => exact par_zero rfl _
  | cons s x ih =>
    refine (par_eq (m := 1) (n := (QA1.locA1.word x).n) _).trans ?_
    rw [lft_pos, rgt_pos, ih, subword]
    cases e ⟨0, Nat.succ_pos _⟩ <;> simp [par, add_comm]

theorem σK_ne_zero {x : K} (hx : x ≠ 0) : σK x ≠ 0 := fun h ↦ hx <| by
  rw [← σK_σ x, h, map_zero]

/-- The map of `B_{x^e}` to `B_x` that starts a dot for each letter omitted by `e` has one nonzero
entry in the column of `Q_{x^e}`, that of the summand `e`. -/
theorem dotted_v (x : List (Fin 1)) (e : Fin x.length → Bool) :
    ∃ d : K, d ≠ 0 ∧ ∀ f, v (dotted QA1.locA1 x e) f (fun _ ↦ true) = if f = pos x e then d else 0 := by
  induction x with
  | nil =>
    refine ⟨1, one_ne_zero, fun f ↦ ?_⟩
    exact ((id_v (𝟙_ QObj) _ _).trans (if_pos (idx_zero rfl _ _))).trans
      (if_pos (idx_zero rfl _ _)).symm
  | cons s x ih =>
    obtain ⟨d, hd, hv⟩ := ih fun i ↦ e i.succ
    simp only [eq_pos_cons]
    let y := subword x fun i ↦ e i.succ
    let D : QA1.locA1.word y ⟶ QA1.locA1.word x := dotted QA1.locA1 x fun i ↦ e i.succ
    let step : ∀ b : Bool, QA1.locA1.word (bif b then s :: y else y) ⟶ QA1.locA1.word (s :: x)
      | true => QA1.objB ◁ D
      | false => (λ_ _).inv ≫ (QA1.startDotM ⊗ₘ D)
    have key : ∀ b : Bool, ∃ d : K, d ≠ 0 ∧ ∀ f, v (step b) f (fun _ ↦ true) =
        if lft (m := 1) (n := (QA1.locA1.word x).n) f = (fun _ ↦ b) ∧
          rgt (m := 1) (n := (QA1.locA1.word x).n) f = pos x fun i ↦ e i.succ then d else 0
      | true => by
        refine ⟨σK d, σK_ne_zero hd, fun f ↦ ?_⟩
        change v (𝟙 QA1.objB) (lft (m := 1) (n := (QA1.locA1.word x).n) f) (fun _ ↦ true) *
          twQ (par fun _ : Fin 1 ↦ true)
            (v D (rgt (m := 1) (n := (QA1.locA1.word x).n) f) fun _ ↦ true) = _
        rw [hv, id_v, par_top, Nat.cast_one, twQ_one, ite_and, apply_ite σK, map_zero, ite_mul,
          one_mul, zero_mul]
      | false => by
        refine ⟨αK * d, mul_ne_zero αK_ne_zero hd, fun f ↦
          (eqToHom_comp_top (QObj.ext (Nat.zero_add _).symm) _ _).trans ?_⟩
        change v QA1.startDotM (lft (m := 1) (n := (QA1.locA1.word x).n) f) (fun _ ↦ true) *
          twQ (par fun _ : Fin 0 ↦ true)
            (v D (rgt (m := 1) (n := (QA1.locA1.word x).n) f) fun _ ↦ true) = _
        rw [hv, par_top, Nat.cast_zero, twQ_zero, ite_and, mul_ite, mul_zero]
        obtain ⟨b, hb⟩ := QA1.cases_idx1 (lft (m := 1) (n := (QA1.locA1.word x).n) f)
        rw [hb]
        cases b <;> simp [QA1.startDotM, funext_iff]
    exact key (e ⟨0, Nat.succ_pos _⟩)

/-- The entry of the start dots that belongs to the summand `x^e`. -/
def entry (x : List (Fin 1)) (e : Fin x.length → Bool) : K := (dotted_v x e).choose

theorem entry_ne_zero (x : List (Fin 1)) (e : Fin x.length → Bool) : entry x e ≠ 0 :=
  (dotted_v x e).choose_spec.1

/-- The coordinates on `B_x` that belong to the summands `x^e`. -/
def wordFrame (x : List (Fin 1)) : Frame ((toKaroubi QObj).obj (QA1.locA1.word x))
    ⟨Fin x.length → Bool, fun e ↦ stdA1.word (subword x e)⟩ :=
  .ofEntries (pos x) (fun e ↦ scal (subword x e).length * (entry x e)⁻¹) (pos_bijective x).1
    (fun e ↦ mul_ne_zero (scal_ne_zero _) (inv_ne_zero (entry_ne_zero x e)))
    (fun e ↦ (congrArg _ (stdWord_n _)).trans (par_pos x e).symm)
    fun f g ↦ by
      obtain ⟨e, rfl⟩ := (pos_bijective x).2 f
      rw [Finset.sum_eq_single e]
      · refine (id_v _ _ _).trans (if_congr ?_ rfl rfl)
        exact ⟨fun h ↦ ⟨rfl, h.symm⟩, fun h ↦ h.2.symm⟩
      · exact fun e' _ he ↦ if_neg fun h ↦ he ((pos_bijective x).1 h.1).symm
      · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- The standardization inverse of the `A₁` model. -/
def standardizationInverse : QA1.locA1.StandardizationInverse stdA1 where
  boxQ := SObj.sbox.comp liftK
  boxQ_algebraMap f := congrArg SObj.sbox (liftK_algebraMap f)
  functor := gFunctor
  objWord x := (wordFrame x).iso
  objReflection y := (reflectionFrame y).iso
  map_inclusion x e := by
    refine ((reflectionFrame _).map_iso (wordFrame x) _).trans (congrArg _ ?_)
    refine Mat_.hom_ext _ _ fun i e' ↦ SObj.hom_ext ?_
    refine (Frame.map_ofEntries _ i e').trans ?_
    have h1 : v (inclusion QA1.locA1 x e).f (pos x e') (fun _ ↦ true) =
        if pos x e' = pos x e then entry x e else 0 :=
      (p_comp_top _ _).trans ((eqToHom_comp_top _ _ _).trans ((dotted_v x e).choose_spec.2 _))
    rw [h1]
    by_cases he : e = e'
    · subst he
      have h2 : SObj.a (summand stdA1 x e i e) = 1 := congrArg SObj.a (dif_pos rfl)
      rw [if_pos rfl, h2, inv_mul_cancel_right₀ (entry_ne_zero x e)]
      exact mul_inv_cancel₀ (scal_ne_zero _)
    · have h2 : SObj.a (summand stdA1 x e i e') = 0 := congrArg SObj.a (dif_neg he)
      rw [if_neg fun h ↦ he ((pos_bijective x).1 h).symm, mul_zero, zero_mul, h2]
  map_boxQ a b q := sends_iff _ _ <| by
    have h1 := ctxOf_top a b (y := []) (z := []) (QA1.locA1.boxQ q)
    have h2 := a_ctxOf a b (y := []) (z := []) (SObj.sbox (liftK q))
    exact (mul_comm _ _).trans (congrArg (· * _) (h1.trans h2.symm))
  map_cap a b s := sends_iff _ _ <| by
    have h : (a ++ [s, s] ++ b).length = (a ++ [] ++ b).length + 2 := by simp; omega
    have h1 := ctxOf_top a b (y := [s, s]) (z := []) (cap QA1.locA1 s)
    have h2 := a_ctxOf a b (capOf stdA1.obj stdA1.cap s)
    have h3 : SObj.a (capOf stdA1.obj stdA1.cap s) = 1 := by
      change 1 * SObj.a (stdA1.obj s ◁ (ρ_ (stdA1.obj s)).hom) = 1
      rw [one_mul, SObj.whiskerLeft_a, SObj.rightUnitor_hom_a, map_one]
    have h4 : ∀ p : ZMod 2, twQ p (-(αKi ^ 2)) = -(αKi ^ 2) := fun p ↦ by
      rcases twQ_cases p with rfl | rfl
      · exact twQ_zero _
      · rw [twQ_one, map_neg, map_pow, σK_αKi, neg_sq]
    rw [h2, h3, map_one, one_mul, h, scal_add_two, mul_comm]
    exact congrArg (· * _) (h1.trans ((congrArg _ (cap_top s)).trans (h4 _)))
  map_vertex a b s t hst := absurd (Subsingleton.elim s t) hst

end ComplementaryLemmas.Standardization.A1
