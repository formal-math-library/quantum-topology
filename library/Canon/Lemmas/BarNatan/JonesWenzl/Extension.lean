/-
Twisted sums of complexes of formal direct sums, and limits of stabilising sequences.
-/
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Twisted sums of complexes and stabilising sequences

* `BarNatan.TwistedSum.twistedSum`: the complex on the formal direct sums `A.X i ⊕ B.X i` with a
  triangular differential: `A` is a subcomplex and `B` the quotient.
* `BarNatan.TwistedSum.exists_replaceSub`, `BarNatan.TwistedSum.exists_replaceQuot`: replacing
  either end by a homotopy equivalent complex gives a homotopy equivalent twisted sum.
* `BarNatan.TwistedSum.Splitting`: a complex that is a degreewise split extension; it is
  isomorphic to a twisted sum.
* `BarNatan.Stabilising.limit`: the limit of a sequence of complexes whose consecutive members
  are identified, differentials included, in every degree from some stage on.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

universe v u

namespace TwistedSum

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The formal direct sum with the summands of `M` followed by those of `N`. -/
abbrev sumObj (M N : Mat_ C) : Mat_ C :=
  ⟨M.ι ⊕ N.ι, fun x => x.rec M.X N.X⟩

/-- The triangular matrix with diagonal `a`, `z` and with `b` from the second part to the first. -/
def triHom {M N M' N' : Mat_ C} (a : M ⟶ M') (b : N ⟶ M') (z : N ⟶ N') :
    sumObj M N ⟶ sumObj M' N'
  | Sum.inl i, Sum.inl j => a i j
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr i, Sum.inl j => b i j
  | Sum.inr i, Sum.inr j => z i j

variable {M N M' N' M'' N'' : Mat_ C}

/-- Triangular matrices are equal when their entries are. -/
theorem triHom_congr {a a' : M ⟶ M'} {b b' : N ⟶ M'} {z z' : N ⟶ N'} (ha : a = a') (hb : b = b')
    (hz : z = z') : triHom a b z = triHom a' b' z' := by
  subst ha hb hz
  rfl

/-- The composite of two triangular matrices. -/
theorem triHom_comp (a : M ⟶ M') (b : N ⟶ M') (z : N ⟶ N') (a' : M' ⟶ M'') (b' : N' ⟶ M'')
    (z' : N' ⟶ N'') :
    triHom a b z ≫ triHom a' b' z' = triHom (a ≫ a') (b ≫ a' + z ≫ b') (z ≫ z') := by
  ext x y
  rw [Mat_.comp_apply, Fintype.sum_sum_type]
  rcases x with x | x <;> rcases y with y | y <;>
    simp [triHom, Mat_.comp_apply, Mat_.add_apply]

/-- The sum of two triangular matrices. -/
theorem triHom_add (a a' : M ⟶ M') (b b' : N ⟶ M') (z z' : N ⟶ N') :
    triHom a b z + triHom a' b' z' = triHom (a + a') (b + b') (z + z') := by
  ext x y
  rw [Mat_.add_apply]
  rcases x with x | x <;> rcases y with y | y <;> simp [triHom, Mat_.add_apply]

/-- The zero triangular matrix. -/
theorem triHom_zero : triHom (0 : M ⟶ M') (0 : N ⟶ M') (0 : N ⟶ N') = 0 := by
  ext x y
  rcases x with x | x <;> rcases y with y | y <;> rfl

/-- The identity is triangular. -/
theorem triHom_id : triHom (𝟙 M) 0 (𝟙 N) = 𝟙 (sumObj M N) := by
  classical
  ext x y
  rcases x with x | x <;> rcases y with y | y
  · by_cases h : x = y
    · subst h; simp [triHom]
    · simp [triHom, Mat_.id_apply_of_ne _ _ _ h,
        Mat_.id_apply_of_ne (sumObj M N) (Sum.inl x) (Sum.inl y) (by simp [h])]
  · simp [triHom, Mat_.id_apply_of_ne (sumObj M N) (Sum.inl x) (Sum.inr y) (by simp)]
  · simp [triHom, Mat_.id_apply_of_ne (sumObj M N) (Sum.inr x) (Sum.inl y) (by simp)]
    rfl
  · by_cases h : x = y
    · subst h; simp [triHom]
    · simp [triHom, Mat_.id_apply_of_ne _ _ _ h,
        Mat_.id_apply_of_ne (sumObj M N) (Sum.inr x) (Sum.inr y) (by simp [h])]

/-- The homotopy relation of triangular matrices, entry by entry. -/
theorem triHom_homotopy {P Q P' Q' P'' Q'' : Mat_ C} {a : P ⟶ M} {b : Q ⟶ M} {z : Q ⟶ N}
    {a' : M ⟶ P} {b' : N ⟶ P} {z' : N ⟶ Q}
    {d₁ : P ⟶ P'} {θ₁ : Q ⟶ P'} {e₁ : Q ⟶ Q'} {h₁ : P' ⟶ P} {k₁ : Q' ⟶ P} {l₁ : Q' ⟶ Q}
    {h₂ : P ⟶ P''} {k₂ : Q ⟶ P''} {l₂ : Q ⟶ Q''} {d₂ : P'' ⟶ P} {θ₂ : Q'' ⟶ P} {e₂ : Q'' ⟶ Q}
    (ha : a ≫ a' = d₁ ≫ h₁ + h₂ ≫ d₂ + 𝟙 P)
    (hb : b ≫ a' + z ≫ b' = θ₁ ≫ h₁ + e₁ ≫ k₁ + (k₂ ≫ d₂ + l₂ ≫ θ₂))
    (hz : z ≫ z' = e₁ ≫ l₁ + l₂ ≫ e₂ + 𝟙 Q) :
    triHom a b z ≫ triHom a' b' z' =
      triHom d₁ θ₁ e₁ ≫ triHom h₁ k₁ l₁ + triHom h₂ k₂ l₂ ≫ triHom d₂ θ₂ e₂ +
        𝟙 (sumObj P Q) := by
  rw [triHom_comp, triHom_comp, triHom_comp, ← triHom_id, triHom_add, triHom_add]
  exact triHom_congr ha (by rw [hb, add_zero]) hz

variable {c : ComplexShape ℤ}

/-- A twisting map from `B` to `A`: it has degree one and anticommutes with the differentials. -/
structure Twist (A B : HomologicalComplex (Mat_ C) c) where
  /-- The components of the twisting map. -/
  θ : ∀ i j, B.X i ⟶ A.X j
  shape : ∀ i j, ¬ c.Rel i j → θ i j = 0
  anti : ∀ i j k, B.d i j ≫ θ j k + θ i j ≫ A.d j k = 0

variable {A A' B B' : HomologicalComplex (Mat_ C) c}

/-- The complex on `A ⊕ B` with the differential twisted by `t`. -/
def twistedSum (t : Twist A B) : HomologicalComplex (Mat_ C) c where
  X i := sumObj (A.X i) (B.X i)
  d i j := triHom (A.d i j) (t.θ i j) (B.d i j)
  shape i j h := by rw [A.shape i j h, B.shape i j h, t.shape i j h, triHom_zero]
  d_comp_d' i j k _ _ := by
    rw [triHom_comp, A.d_comp_d, B.d_comp_d, add_comm, t.anti, triHom_zero]

/-- A twist composed with a chain map out of the subcomplex. -/
def Twist.post (t : Twist A B) (f : A ⟶ A') : Twist A' B where
  θ i j := t.θ i j ≫ f.f j
  shape i j h := by rw [t.shape i j h, Limits.zero_comp]
  anti i j k := by
    rw [Category.assoc, HomologicalComplex.Hom.comm, ← Category.assoc, ← Category.assoc,
      ← Preadditive.add_comp, t.anti, Limits.zero_comp]

/-- A twist composed with a chain map into the quotient complex. -/
def Twist.pre (t : Twist A B) (g : B' ⟶ B) : Twist A B' where
  θ i j := g.f i ≫ t.θ i j
  shape i j h := by rw [t.shape i j h, Limits.comp_zero]
  anti i j k := by
    rw [← Category.assoc, ← HomologicalComplex.Hom.comm, Category.assoc, Category.assoc,
      ← Preadditive.comp_add, t.anti, Limits.comp_zero]

/-- A triangular chain map between twisted sums. -/
def mapTri {t : Twist A B} {t' : Twist A' B'} (a : A ⟶ A') (q : ∀ i, B.X i ⟶ A'.X i)
    (z : B ⟶ B')
    (hq : ∀ i j, c.Rel i j →
      q i ≫ A'.d i j + z.f i ≫ t'.θ i j = t.θ i j ≫ a.f j + B.d i j ≫ q j) :
    twistedSum t ⟶ twistedSum t' where
  f i := triHom (a.f i) (q i) (z.f i)
  comm' i j hij := by
    change triHom _ _ _ ≫ triHom _ _ _ = triHom _ _ _ ≫ triHom _ _ _
    rw [triHom_comp, triHom_comp, HomologicalComplex.Hom.comm, HomologicalComplex.Hom.comm,
      hq i j hij]

/-- The map of twisted sums induced by a chain map of the subcomplexes. -/
def postMap (t : Twist A B) (f : A ⟶ A') : twistedSum t ⟶ twistedSum (t.post f) :=
  mapTri f (fun _ => 0) (𝟙 B) fun i j _ => by simp [Twist.post]

/-- The map of twisted sums induced by a chain map of the quotient complexes. -/
def preMap (t : Twist A B) (g : B' ⟶ B) : twistedSum (t.pre g) ⟶ twistedSum t :=
  mapTri (𝟙 A) (fun _ => 0) g fun i j _ => by simp [Twist.pre]

/-- The correction term of a homotopy on the subcomplex. -/
def subCorrection (t : Twist A B) {φ ψ : A ⟶ A} (h : Homotopy φ ψ) (i : ℤ) : B.X i ⟶ A.X i :=
  t.θ i (c.next i) ≫ h.hom (c.next i) i

/-- The correction term of a homotopy on the quotient complex. -/
def quotCorrection (t : Twist A B) {φ ψ : B ⟶ B} (h : Homotopy φ ψ) (i : ℤ) : B.X i ⟶ A.X i :=
  h.hom i (c.prev i) ≫ t.θ (c.prev i) i

/-- The correction term makes up for a chain map homotopic to the identity of the subcomplex. -/
theorem subCorrection_comm (t : Twist A B) {φ : A ⟶ A} (h : Homotopy φ (𝟙 A)) {i j : ℤ}
    (hij : c.Rel i j) :
    subCorrection t h i ≫ A.d i j + t.θ i j =
      t.θ i j ≫ φ.f j + B.d i j ≫ subCorrection t h j := by
  have e := congrArg (t.θ i j ≫ ·) (h.comm j)
  simp only [dNext, prevD, AddMonoidHom.mk'_apply, Preadditive.comp_add,
    HomologicalComplex.id_f, Category.comp_id] at e
  rw [e, subCorrection, subCorrection, c.next_eq' hij, c.prev_eq' hij]
  have a := congrArg (· ≫ h.hom (c.next j) j) (t.anti i j (c.next j))
  simp only [Preadditive.add_comp, Category.assoc, Limits.zero_comp] at a
  rw [eq_neg_of_add_eq_zero_right a]
  simp only [Category.assoc]
  abel

/-- The correction term makes up for a chain map homotopic to the identity of the quotient. -/
theorem quotCorrection_comm (t : Twist A B) {φ : B ⟶ B} (h : Homotopy φ (𝟙 B)) {i j : ℤ}
    (hij : c.Rel i j) :
    quotCorrection t h i ≫ A.d i j + φ.f i ≫ t.θ i j =
      t.θ i j + B.d i j ≫ quotCorrection t h j := by
  have e := congrArg (· ≫ t.θ i j) (h.comm i)
  simp only [dNext, prevD, AddMonoidHom.mk'_apply, Preadditive.add_comp,
    HomologicalComplex.id_f, Category.id_comp, Category.assoc] at e
  rw [e, quotCorrection, quotCorrection, c.next_eq' hij, c.prev_eq' hij]
  have a := congrArg (h.hom i (c.prev i) ≫ ·) (t.anti (c.prev i) i j)
  simp only [Preadditive.comp_add, Limits.comp_zero] at a
  simp only [Category.assoc]
  rw [eq_neg_of_add_eq_zero_left a]
  abel

/-- A left homotopy inverse of the map induced on the subcomplex. -/
def subInv (t : Twist A B) (e : HomotopyEquiv A A') :
    twistedSum (t.post e.hom) ⟶ twistedSum t :=
  mapTri e.inv (subCorrection t e.homotopyHomInvId) (𝟙 B) fun i j hij => by
    simpa [Twist.post, Category.assoc] using subCorrection_comm t e.homotopyHomInvId hij

/-- The triangular automorphism that relates the two twists, for the subcomplex. -/
def subShear (t : Twist A B) (e : HomotopyEquiv A A') :
    twistedSum ((t.post e.hom).post e.inv) ≅ twistedSum t where
  hom := mapTri (𝟙 A) (subCorrection t e.homotopyHomInvId) (𝟙 B) fun i j hij => by
    simpa [Twist.post, Category.assoc] using subCorrection_comm t e.homotopyHomInvId hij
  inv := mapTri (𝟙 A) (fun i => -subCorrection t e.homotopyHomInvId i) (𝟙 B) fun i j hij => by
    have := subCorrection_comm t e.homotopyHomInvId hij
    simp only [HomologicalComplex.comp_f] at this
    simp [Twist.post, Category.assoc]
    rw [← sub_eq_zero] at this ⊢
    rw [← neg_eq_zero, ← this]
    abel
  hom_inv_id := by
    ext1 i
    change triHom _ _ _ ≫ triHom _ _ _ = 𝟙 (sumObj (A.X i) (B.X i))
    rw [triHom_comp, ← triHom_id]
    exact triHom_congr (by simp) (by simp) (by simp)
  inv_hom_id := by
    ext1 i
    change triHom _ _ _ ≫ triHom _ _ _ = 𝟙 (sumObj (A.X i) (B.X i))
    rw [triHom_comp, ← triHom_id]
    exact triHom_congr (by simp) (by simp) (by simp)

/-- The map induced on the subcomplex is followed by its inverse up to homotopy. -/
def subHomotopy (t : Twist A B) (e : HomotopyEquiv A A') :
    Homotopy (postMap t e.hom ≫ subInv t e) (𝟙 (twistedSum t)) where
  hom i j := triHom (e.homotopyHomInvId.hom i j) 0 0
  zero i j h := by rw [e.homotopyHomInvId.zero i j h]; exact triHom_zero
  comm i := triHom_homotopy (by simpa [dNext, prevD] using e.homotopyHomInvId.comm i)
    (by simp [subCorrection]) (by simp)

/-- A map with homotopy inverses on either side is a homotopy equivalence. -/
theorem nonempty_homotopyEquiv_of_inverses {V : Type*} [Category V] [Preadditive V]
    {K L : HomologicalComplex V c} (f : K ⟶ L) (g : L ⟶ K) (f' : K ⟶ L)
    (h₁ : Homotopy (f ≫ g) (𝟙 K)) (h₂ : Homotopy (g ≫ f') (𝟙 L)) :
    Nonempty (HomotopyEquiv K L) := by
  have h : Homotopy f f' :=
    ((Homotopy.ofEq (Category.comp_id f).symm).trans (h₂.symm.compLeft f)).trans
      ((Homotopy.ofEq (Category.assoc _ _ _).symm).trans
        ((h₁.compRight f').trans (Homotopy.ofEq (Category.id_comp f'))))
  exact ⟨{ hom := f, inv := g, homotopyHomInvId := h₁,
           homotopyInvHomId := (h.compLeft g).trans h₂ }⟩

/-- **Replacing the subcomplex of a twisted sum by a homotopy equivalent complex.** -/
theorem exists_replaceSub (t : Twist A B) (e : HomotopyEquiv A A') :
    Nonempty (HomotopyEquiv (twistedSum t) (twistedSum (t.post e.hom))) := by
  have hfac : subInv t e = postMap (t.post e.hom) e.inv ≫ (subShear t e).hom := by
    ext1 i
    change triHom _ _ _ = triHom _ _ _ ≫ triHom _ _ _
    rw [triHom_comp]
    exact triHom_congr (by simp) (by simp) (by simp)
  refine nonempty_homotopyEquiv_of_inverses (postMap t e.hom) (subInv t e)
    ((subShear t e).inv ≫ subInv (t.post e.hom) e.symm) (subHomotopy t e) ?_
  exact (Homotopy.ofEq ((congrArg (· ≫ _) hfac).trans ((Category.assoc _ _ _).trans
    (congrArg (postMap (t.post e.hom) e.inv ≫ ·)
      ((subShear t e).hom_inv_id_assoc _))))).trans (subHomotopy (t.post e.hom) e.symm)

/-- A right homotopy inverse of the map induced on the quotient complex. -/
def quotInv (t : Twist A B) (e : HomotopyEquiv B B') :
    twistedSum t ⟶ twistedSum (t.pre e.inv) :=
  mapTri (𝟙 A) (quotCorrection t e.homotopyHomInvId) e.hom fun i j hij => by
    simpa [Twist.pre, Category.assoc] using quotCorrection_comm t e.homotopyHomInvId hij

/-- The triangular automorphism that relates the two twists, for the quotient complex. -/
def quotShear (t : Twist A B) (e : HomotopyEquiv B B') :
    twistedSum t ≅ twistedSum ((t.pre e.inv).pre e.hom) where
  hom := mapTri (𝟙 A) (quotCorrection t e.homotopyHomInvId) (𝟙 B) fun i j hij => by
    simpa [Twist.pre, Category.assoc] using quotCorrection_comm t e.homotopyHomInvId hij
  inv := mapTri (𝟙 A) (fun i => -quotCorrection t e.homotopyHomInvId i) (𝟙 B) fun i j hij => by
    have := quotCorrection_comm t e.homotopyHomInvId hij
    simp only [HomologicalComplex.comp_f] at this
    simp [Twist.pre]
    rw [← sub_eq_zero] at this ⊢
    rw [← neg_eq_zero, ← this]
    simp only [Category.assoc]
    abel
  hom_inv_id := by
    ext1 i
    change triHom _ _ _ ≫ triHom _ _ _ = 𝟙 (sumObj (A.X i) (B.X i))
    rw [triHom_comp, ← triHom_id]
    exact triHom_congr (by simp) (by simp) (by simp)
  inv_hom_id := by
    ext1 i
    change triHom _ _ _ ≫ triHom _ _ _ = 𝟙 (sumObj (A.X i) (B.X i))
    rw [triHom_comp, ← triHom_id]
    exact triHom_congr (by simp) (by simp) (by simp)

/-- The inverse followed by the map induced on the quotient complex is homotopic to the
identity. -/
def quotHomotopy (t : Twist A B) (e : HomotopyEquiv B B') :
    Homotopy (quotInv t e ≫ preMap t e.inv) (𝟙 (twistedSum t)) where
  hom i j := triHom 0 0 (e.homotopyHomInvId.hom i j)
  zero i j h := by rw [e.homotopyHomInvId.zero i j h]; exact triHom_zero
  comm i := triHom_homotopy (by simp) (by simp [quotCorrection])
    (by simpa [dNext, prevD] using e.homotopyHomInvId.comm i)

/-- **Replacing the quotient of a twisted sum by a homotopy equivalent complex.** -/
theorem exists_replaceQuot (t : Twist A B) (e : HomotopyEquiv B B') :
    Nonempty (HomotopyEquiv (twistedSum t) (twistedSum (t.pre e.inv))) := by
  have hfac : quotInv t e = (quotShear t e).hom ≫ preMap (t.pre e.inv) e.hom := by
    ext1 i
    change triHom _ _ _ = triHom _ _ _ ≫ triHom _ _ _
    rw [triHom_comp]
    exact triHom_congr (by simp) (by simp) (by simp)
  obtain ⟨E⟩ := nonempty_homotopyEquiv_of_inverses
    (quotInv (t.pre e.inv) e.symm ≫ (quotShear t e).inv) (quotInv t e) (preMap t e.inv)
    ((Homotopy.ofEq ((congrArg ((quotInv (t.pre e.inv) e.symm ≫ (quotShear t e).inv) ≫ ·)
      hfac).trans ((Category.assoc _ _ _).trans (congrArg (quotInv (t.pre e.inv) e.symm ≫ ·)
        ((quotShear t e).inv_hom_id_assoc _))))).trans (quotHomotopy (t.pre e.inv) e.symm))
    (quotHomotopy t e)
  exact ⟨E.symm⟩

/-- **Replacing both ends of a twisted sum.** -/
theorem exists_replace (t : Twist A B) (eA : HomotopyEquiv A A') (eB : HomotopyEquiv B B') :
    ∃ t' : Twist A' B', Nonempty (HomotopyEquiv (twistedSum t) (twistedSum t')) := by
  obtain ⟨E₁⟩ := exists_replaceSub t eA
  obtain ⟨E₂⟩ := exists_replaceQuot (t.post eA.hom) eB
  exact ⟨_, ⟨E₁.trans E₂⟩⟩

/-- The inclusion of the subcomplex into a twisted sum. -/
def incl (t : Twist A B) : A ⟶ twistedSum t where
  f i := fun x y => Sum.rec (motive := fun y => (A.X i).X x ⟶ (sumObj (A.X i) (B.X i)).X y)
    (fun y => (𝟙 (A.X i) : Mat_.Hom _ _) x y) (fun _ => 0) y
  comm' i j _ := by
    ext x y
    change ∑ w : (A.X i).ι ⊕ (B.X i).ι, _ = ∑ w : (A.X j).ι, _
    rw [Fintype.sum_sum_type]
    rcases y with y | y
    · refine Eq.trans ?_ ((congrFun (congrFun (Category.id_comp (A.d i j)) x) y).trans
        (congrFun (congrFun (Category.comp_id (A.d i j)) x) y).symm)
      exact (congrArg (_ + ·) (Finset.sum_eq_zero fun w _ => Limits.zero_comp)).trans (add_zero _)
    · exact ((congrArg₂ (· + ·) (Finset.sum_eq_zero fun w _ => Limits.comp_zero)
        (Finset.sum_eq_zero fun w _ => Limits.zero_comp)).trans (add_zero 0)).trans
          (Finset.sum_eq_zero fun w _ => Limits.comp_zero).symm

/-- The projection of a twisted sum to the quotient complex. -/
def proj (t : Twist A B) : twistedSum t ⟶ B where
  f i := fun x y => Sum.rec (motive := fun x => (sumObj (A.X i) (B.X i)).X x ⟶ (B.X i).X y)
    (fun _ => 0) (fun x => (𝟙 (B.X i) : Mat_.Hom _ _) x y) x
  comm' i j _ := by
    ext x y
    change ∑ w : (B.X i).ι, _ = ∑ w : (A.X j).ι ⊕ (B.X j).ι, _
    rw [Fintype.sum_sum_type]
    rcases x with x | x
    · exact (Finset.sum_eq_zero fun w _ => Limits.zero_comp).trans
        ((congrArg₂ (· + ·) (Finset.sum_eq_zero fun w _ => Limits.comp_zero)
          (Finset.sum_eq_zero fun w _ => Limits.zero_comp)).trans (add_zero 0)).symm
    · refine ((congrFun (congrFun (Category.id_comp (B.d i j)) x) y).trans
        (congrFun (congrFun (Category.comp_id (B.d i j)) x) y).symm).trans ?_
      exact ((congrArg (· + _) (Finset.sum_eq_zero fun w _ => Limits.comp_zero)).trans
        (zero_add _)).symm

/-- A degreewise split extension of complexes: `K` contains `A` with quotient `B`. -/
structure Splitting (A B K : HomologicalComplex (Mat_ C) c) where
  /-- The inclusion of the subcomplex. -/
  incl : A ⟶ K
  /-- The projection to the quotient complex. -/
  proj : K ⟶ B
  /-- The retraction in every degree. -/
  ret : ∀ i, K.X i ⟶ A.X i
  /-- The section in every degree. -/
  sec : ∀ i, B.X i ⟶ K.X i
  incl_ret : ∀ i, incl.f i ≫ ret i = 𝟙 (A.X i)
  sec_proj : ∀ i, sec i ≫ proj.f i = 𝟙 (B.X i)
  total : ∀ i, ret i ≫ incl.f i + proj.f i ≫ sec i = 𝟙 (K.X i)
  incl_proj : ∀ i, incl.f i ≫ proj.f i = 0

namespace Splitting

variable {K : HomologicalComplex (Mat_ C) c}

/-- The section followed by the retraction is zero. -/
theorem sec_ret (s : Splitting A B K) (i : ℤ) : s.sec i ≫ s.ret i = 0 := by
  have h := congrArg (fun x => s.sec i ≫ x ≫ s.ret i) (s.total i)
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, s.incl_ret,
    Category.comp_id, Category.id_comp, reassoc_of% (s.sec_proj i)] at h
  exact add_eq_left.1 h

/-- The twisting map of a degreewise split extension. -/
def twist (s : Splitting A B K) : Twist A B where
  θ i j := s.sec i ≫ K.d i j ≫ s.ret j
  shape i j h := by rw [K.shape i j h, Limits.zero_comp, Limits.comp_zero]
  anti i j k := by
    have h : s.sec i ≫ K.d i j ≫ (s.ret j ≫ s.incl.f j + s.proj.f j ≫ s.sec j) ≫ K.d j k ≫
        s.ret k = 0 := by
      rw [s.total, Category.id_comp, ← Category.assoc (K.d i j), K.d_comp_d, Limits.zero_comp,
        Limits.comp_zero]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc] at h
    rw [reassoc_of% (s.incl.comm j k), ← reassoc_of% (s.proj.comm i j),
      reassoc_of% (s.sec_proj i), s.incl_ret, Category.comp_id] at h
    rw [add_comm] at h
    simpa only [Category.assoc] using h

/-- The comparison from the extension to the twisted sum, in one degree. -/
def toSum (s : Splitting A B K) (i : ℤ) : K.X i ⟶ sumObj (A.X i) (B.X i) :=
  fun x y => Sum.rec (motive := fun y => (K.X i).X x ⟶ (sumObj (A.X i) (B.X i)).X y)
    (fun y => s.ret i x y) (fun y => s.proj.f i x y) y

/-- The comparison from the twisted sum to the extension, in one degree. -/
def ofSum (s : Splitting A B K) (i : ℤ) : sumObj (A.X i) (B.X i) ⟶ K.X i
  | Sum.inl x, y => s.incl.f i x y
  | Sum.inr x, y => s.sec i x y

/-- A degreewise split extension is isomorphic to its twisted sum. -/
def iso (s : Splitting A B K) : K ≅ twistedSum s.twist :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i =>
      { hom := s.toSum i
        inv := s.ofSum i
        hom_inv_id := by
          refine Eq.trans ?_ (s.total i)
          ext x y
          change ∑ w : (A.X i).ι ⊕ (B.X i).ι, _ =
            (∑ w : (A.X i).ι, s.ret i x w ≫ s.incl.f i w y) +
              ∑ w : (B.X i).ι, s.proj.f i x w ≫ s.sec i w y
          rw [Fintype.sum_sum_type]
          rfl
        inv_hom_id := by
          change _ = 𝟙 (sumObj (A.X i) (B.X i))
          rw [← triHom_id]
          ext x y
          rcases x with x | x <;> rcases y with y | y
          · exact congrFun (congrFun (s.incl_ret i) x) y
          · exact congrFun (congrFun (s.incl_proj i) x) y
          · exact congrFun (congrFun (s.sec_ret i) x) y
          · exact congrFun (congrFun (s.sec_proj i) x) y })
    (fun i j _ => by
      have hr : K.d i j ≫ s.ret j =
          s.ret i ≫ A.d i j + s.proj.f i ≫ s.sec i ≫ K.d i j ≫ s.ret j := by
        conv_lhs => rw [← Category.id_comp (K.d i j), ← s.total i]
        simp only [Preadditive.add_comp, Category.assoc]
        rw [reassoc_of% (s.incl.comm i j), s.incl_ret, Category.comp_id]
      ext x y
      change ∑ w : (A.X i).ι ⊕ (B.X i).ι, _ = ∑ w : (K.X j).ι, _
      rw [Fintype.sum_sum_type]
      rcases y with y | y
      · exact (congrFun (congrFun hr x) y).symm
      · refine (congrArg (· + _) (Finset.sum_eq_zero fun w _ => Limits.comp_zero)).trans
          ((zero_add _).trans ?_)
        exact congrFun (congrFun (s.proj.comm i j) x) y)

/-- A degreewise split extension of complexes with homotopy equivalent replacements of both ends
is homotopy equivalent to a twisted sum of the replacements. -/
theorem exists_replace (s : Splitting A B K) (eA : HomotopyEquiv A A') (eB : HomotopyEquiv B B') :
    ∃ t' : Twist A' B', Nonempty (HomotopyEquiv K (twistedSum t')) := by
  obtain ⟨t', ⟨E⟩⟩ := TwistedSum.exists_replace s.twist eA eB
  exact ⟨t', ⟨(HomotopyEquiv.ofIso s.iso).trans E⟩⟩

end Splitting

end TwistedSum

namespace Stabilising

variable {V : Type u} [Category.{v} V] [Preadditive V] {c : ComplexShape ℤ}
  {K : ℕ → HomologicalComplex V c} (N : ℤ → ℕ)
  (e : ∀ i k, N i ≤ k → ((K k).X i ≅ (K (k + 1)).X i))
  (he : ∀ i j k (hi : N i ≤ k) (hj : N j ≤ k),
    (K k).d i j ≫ (e j k hj).hom = (e i k hi).hom ≫ (K (k + 1)).d i j)

/-- The identification of the chain object at the stage `N i` with that `t` stages later. -/
def stepsIso (i : ℤ) : ∀ t : ℕ, (K (N i)).X i ≅ (K (N i + t)).X i
  | 0 => Iso.refl _
  | t + 1 => stepsIso i t ≪≫ e i (N i + t) (Nat.le_add_right _ _)

/-- The identification of the stable chain object with that of a later stage. -/
def stageIso (i : ℤ) {m : ℕ} (h : N i ≤ m) : (K (N i)).X i ≅ (K m).X i :=
  stepsIso N e i (m - N i) ≪≫ eqToIso (by rw [Nat.add_sub_cancel' h])

/-- Moving one stage on. -/
theorem stageIso_succ (i : ℤ) {m : ℕ} (h : N i ≤ m) :
    stageIso N e i (h.trans m.le_succ) = stageIso N e i h ≪≫ e i m h := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  have key : ∀ (m : ℕ) (hm : N i + t = m) (h₀ : N i ≤ m) (h₁ : N i ≤ m + 1),
      stageIso N e i h₁ = stageIso N e i h₀ ≪≫ e i m h₀ := by
    intro m hm h₀ h₁
    subst hm
    have aux : ∀ (a : ℕ), a = t → ∀ (q : (K (N i + a)).X i = (K (N i + t)).X i)
        (b : ℕ), b = t + 1 → ∀ (q' : (K (N i + b)).X i = (K (N i + t + 1)).X i),
        stepsIso N e i b ≪≫ eqToIso q' =
          (stepsIso N e i a ≪≫ eqToIso q) ≪≫ e i (N i + t) h₀ := by
      intro a ha q b hb q'
      subst ha hb
      ext
      simp [stepsIso]
    exact aux _ (by omega) _ _ (by omega) _
  exact key _ rfl h (h.trans (Nat.le_succ _))

include he in
/-- The stable differential computed at a later stage does not depend on the stage. -/
theorem stage_d_eq (i j : ℤ) {m m' : ℕ} (hi : N i ≤ m) (hj : N j ≤ m) (hm : m ≤ m') :
    (stageIso N e i hi).hom ≫ (K m).d i j ≫ (stageIso N e j hj).inv =
      (stageIso N e i (hi.trans hm)).hom ≫ (K m').d i j ≫
        (stageIso N e j (hj.trans hm)).inv := by
  induction m', hm using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    rw [ih, stageIso_succ N e i (hi.trans hl), stageIso_succ N e j (hj.trans hl)]
    simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc]
    rw [← reassoc_of% (he i j l (hi.trans hl) (hj.trans hl)), Iso.hom_inv_id_assoc]

/-- The limit of a stabilising sequence of complexes. -/
def limit : HomologicalComplex V c where
  X i := (K (N i)).X i
  d i j := (stageIso N e i (le_max_left _ (N j))).hom ≫ (K (max (N i) (N j))).d i j ≫
    (stageIso N e j (le_max_right _ _)).inv
  shape i j h := by rw [(K _).shape i j h, Limits.zero_comp, Limits.comp_zero]
  d_comp_d' i j k _ _ := by
    rw [stage_d_eq N e he i j _ _ (le_max_left _ (max (N j) (N k))),
      stage_d_eq N e he j k _ _ (le_max_right (max (N i) (N j)) _)]
    simp

/-- **The limit agrees with every late enough stage**, differentials included. -/
theorem limit_d {i j : ℤ} {m : ℕ} (hi : N i ≤ m) (hj : N j ≤ m) :
    (limit N e he).d i j = (stageIso N e i hi).hom ≫ (K m).d i j ≫ (stageIso N e j hj).inv :=
  stage_d_eq N e he i j _ _ (max_le hi hj)

end Stabilising

end BarNatan

end
