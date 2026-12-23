import Canon.Lemmas.FurtherTheory.DefectBord.ClosedBordism
import Canon.Lemmas.FurtherTheory.PointDefects.Raise

/-!
# Defect data by recursion on the dimension

The source defines defect data and their category of bordisms together, by recursion: data of
dimension `n + 1` are data of dimension `n` for the strata of positive dimension, a set of labels of
points, and around each of these, for each sign, the class of a decorated sphere in the category of
bordisms over the data of dimension `n`.

* `DefectTQFT.DefectDataSanity.RecursiveData n`: data of dimension `n + 1` in this form.
* `DefectTQFT.DefectDataSanity.restrict`: defect data in this form.
* `DefectTQFT.DefectDataSanity.restrict_bijective`: all data in this form arise, each exactly once.
-/

noncomputable section

open CategoryTheory

namespace DefectTQFT.DefectDataSanity

open StratifiedComplex _root_.FurtherTheory.PointDefects DefectTQFT.FurtherTheory

variable {n : ℕ}

/-- The sphere of dimension `n` with the bulk label only, as the boundary of a simplex. -/
def plainSphere (n : ℕ) (o : ℤˣ) : StratifiedComplex (bulkLabels.{0} n) 0 :=
  joinSphere 0 ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ o (StratifiedComplex.empty (bulkLabels.{0} n) (n + 1))

/-- The complex `T` is `S` with all indices raised by one. -/
def IsRaised {L : Fin (n + 2) → Type} {c : ℕ}
    (S : StratifiedComplex (fun i : Fin (n + 1) => L i.succ) c) (T : StratifiedComplex L (c + 1)) :
    Prop :=
  (∀ s, T.label s = (S.label s).map fun x => ⟨x.1.succ, x.2⟩) ∧ T.orient = S.orient

theorem IsRaised.eq {L : Fin (n + 2) → Type} {c : ℕ}
    {S : StratifiedComplex (fun i : Fin (n + 1) => L i.succ) c} {T : StratifiedComplex L (c + 1)}
    (h : IsRaised S T) : raise S = T :=
  StratifiedComplex.ext (funext fun s => (h.1 s).symm) h.2.symm

/-- Defect data of dimension `n + 1` by recursion. -/
structure RecursiveData (n : ℕ) where
  /-- The data of dimension `n`, for the strata of positive dimension. -/
  boundary : DefectData.{0} n
  /-- The labels of points. -/
  Point : Type
  /-- The class of the decorated sphere around a point, as a morphism of bordisms. -/
  sphere : Point → ℤˣ → (DefectObj.empty boundary ⟶ DefectObj.empty boundary)
  exists_plainSphere : ∀ x ε,
    ∃ (M : DefectBordism (DefectObj.empty boundary) (DefectObj.empty boundary)) (o : ℤˣ),
      M.toHom = sphere x ε ∧ Equivalent M.complex.underlying (plainSphere n o)
  sphere_neg : ∀ x,
    ∃ M N : DefectBordism (DefectObj.empty boundary) (DefectObj.empty boundary),
      M.toHom = sphere x 1 ∧ N.toHom = sphere x (-1) ∧ N.complex = M.complex.reverse

section Restrict

variable {D : DefectData.{0} (n + 1)}

variable (D) in
/-- The sphere around a point, with all indices lowered by one. -/
theorem exists_lowered (x : D.Label 0) (ε : ℤˣ) :
    ∃ (M : DefectBordism (DefectObj.empty (tail D)) (DefectObj.empty (tail D))) (o : ℤˣ),
      Class.mk (raise M.complex) = D.adjacency 0 x ε ∧
        Equivalent M.complex.underlying (plainSphere n o) := by
  obtain ⟨S, hS, hm, o, he⟩ := D.exists_isDefectSphere 0 x ε
  obtain ⟨P, rfl⟩ := exists_raise_eq S
  exact ⟨closedBordism ⟨P, fun v hv => isModelledAt_tail_iff.2 (hm v (faces_raise.superset hv))⟩,
    o, hS, equivalent_underlying_raise_iff.1 he⟩

/-- Bordisms between empty manifolds agree when their complexes with raised indices do. -/
theorem toHom_eq_iff {M N : DefectBordism (DefectObj.empty (tail D)) (DefectObj.empty (tail D))} :
    M.toHom = N.toHom ↔ Class.mk (raise M.complex) = Class.mk (raise N.complex) :=
  (toHom_eq_iff_of_empty M N).trans (equivalent_raise.symm.trans class_mk_eq_mk_iff.symm)

/-- The reverse of a bordism between empty manifolds. -/
theorem exists_reverse (M : DefectBordism (DefectObj.empty (tail D)) (DefectObj.empty (tail D))) :
    ∃ N : DefectBordism (DefectObj.empty (tail D)) (DefectObj.empty (tail D)),
      N.complex = M.complex.reverse :=
  ⟨closedBordism ⟨M.complex.reverse, fun v hv => isModelledAt_tail_iff.2
    ((congrArg (IsModelledAt D.adjacency · v) reverse_raise).mp
      ((isModelledAt_tail_iff.1 ((closedPart M).2 v hv)).reverse one_pos))⟩, rfl⟩

variable (D) in
theorem exists_lowered_neg (x : D.Label 0) :
    ∃ M N : DefectBordism (DefectObj.empty (tail D)) (DefectObj.empty (tail D)),
      M.toHom = (exists_lowered D x 1).choose.toHom ∧
        N.toHom = (exists_lowered D x (-1)).choose.toHom ∧ N.complex = M.complex.reverse := by
  obtain ⟨-, h, -⟩ := (exists_lowered D x 1).choose_spec
  obtain ⟨-, h', -⟩ := (exists_lowered D x (-1)).choose_spec
  obtain ⟨N, hN⟩ := exists_reverse (exists_lowered D x 1).choose
  refine ⟨_, N, rfl, toHom_eq_iff.2 (Eq.trans ?_ h'.symm), hN⟩
  exact (congrArg (fun K => Class.mk (raise K)) hN).trans
    ((congrArg Class.mk reverse_raise.symm).trans
      ((congrArg Class.reverse h).trans (D.adjacency_neg 0 x).symm))

variable (D) in
/-- The data `D` in the recursive form: without the labels of points, and with the spheres around
points as morphisms. -/
def restrict : RecursiveData n where
  boundary := tail D
  Point := D.Label 0
  sphere x ε := (exists_lowered D x ε).choose.toHom
  exists_plainSphere x ε := ⟨_, (exists_lowered D x ε).choose_spec.imp fun _ h => ⟨rfl, h.2⟩⟩
  sphere_neg := exists_lowered_neg D

/-- A bordism represents the sphere around a point when its complex with raised indices does. -/
theorem toHom_eq_sphere_iff {x : (restrict D).Point} {ε : ℤˣ}
    {M : DefectBordism (DefectObj.empty (tail D)) (DefectObj.empty (tail D))} :
    M.toHom = (restrict D).sphere x ε ↔ Class.mk (raise M.complex) = D.adjacency 0 x ε :=
  toHom_eq_iff.trans (Eq.congr_right (exists_lowered D x ε).choose_spec.choose_spec.1)

end Restrict

section Injective

/-- The complexes that represent the sphere around a point. -/
def HasSphere (R : RecursiveData n) (x : R.Point) (ε : ℤˣ)
    (K : StratifiedComplex R.boundary.Label 0) : Prop :=
  ∃ M : DefectBordism (DefectObj.empty R.boundary) (DefectObj.empty R.boundary),
    M.toHom = R.sphere x ε ∧ M.complex = K

theorem restrict_injective :
    Function.Injective (restrict : DefectData.{0} (n + 1) → RecursiveData n) := by
  rintro ⟨L, a, hn, he⟩ ⟨L', a', hn', he'⟩ h
  obtain rfl : L = L' := funext fun i => by
    induction i using Fin.cases with
    | zero => exact congrArg RecursiveData.Point h
    | succ i => exact congrFun (congrArg (fun R : RecursiveData n => R.boundary.Label) h) i
  have h₁ : HEq (restrict ⟨L, a, hn, he⟩).boundary.adjacency
    (restrict ⟨L, a', hn', he'⟩).boundary.adjacency := by rw [h]
  have h₂ : HEq (HasSphere (restrict ⟨L, a, hn, he⟩))
    (HasSphere (restrict ⟨L, a', hn', he'⟩)) := by rw [h]
  obtain rfl : a = a' := funext fun i => funext fun x => funext fun ε => by
    induction i using Fin.cases with
    | zero =>
      obtain ⟨-, h, -⟩ := (exists_lowered ⟨L, a, hn, he⟩ x ε).choose_spec
      obtain ⟨M, hM, hK⟩ := (congrFun (congrFun (congrFun (eq_of_heq h₂) x) ε) _).mp ⟨_, rfl, rfl⟩
      exact h.symm.trans ((congrArg (fun K => Class.mk (raise K)) hK.symm).trans
        (toHom_eq_sphere_iff (D := ⟨L, a', hn', he'⟩).1 hM))
    | succ i =>
      exact ((mk_eq_mk_tailSphere_iff ⟨L, a, hn, he⟩).1 rfl).symm.trans
        ((mk_eq_mk_tailSphere_iff ⟨L, a', hn', he'⟩).1
          (congrFun (congrFun (congrFun (eq_of_heq h₁) i) x) ε))
  rfl

end Injective

section Surjective

variable {L : Fin (n + 2) → Type} {c : ℕ}

/-- The class of a complex with all indices raised by one. -/
def raiseClass : Class (fun i : Fin (n + 1) => L i.succ) c → Class L (c + 1) :=
  Quot.map raise fun _ _ => equivalent_raise.2

theorem raiseClass_injective : Function.Injective (raiseClass (L := L) (c := c)) := by
  rintro ⟨P⟩ ⟨Q⟩ h
  exact class_mk_eq_mk_iff.2 (equivalent_raise.1 (class_mk_eq_mk_iff.1 h))

theorem raiseClass_reverse (C : Class (fun i : Fin (n + 1) => L i.succ) c) :
    raiseClass C.reverse = (raiseClass C).reverse := by
  obtain ⟨P⟩ := C
  exact congrArg Class.mk reverse_raise.symm

variable {R : RecursiveData n}

variable (R) in
/-- The labels of `R` in all dimensions. -/
def extendLabel : Fin (n + 2) → Type := Fin.cases R.Point R.boundary.Label

variable (R) in
/-- The spheres of `R` in all dimensions. -/
def extendAdjacency :
    ∀ i : Fin (n + 1), extendLabel R i.castSucc → ℤˣ → Class (extendLabel R) (i + 1) :=
  Fin.cases (fun x ε => raiseClass (.mk (R.exists_plainSphere x ε).choose.complex))
    fun i y ε => raiseClass (R.boundary.adjacency i y ε)

theorem extendAdjacency_zero {x : R.Point} {ε : ℤˣ}
    {M : DefectBordism (DefectObj.empty R.boundary) (DefectObj.empty R.boundary)}
    (hM : M.toHom = R.sphere x ε) : extendAdjacency R 0 x ε = raiseClass (.mk M.complex) :=
  congrArg raiseClass (class_mk_eq_mk_iff.2 ((toHom_eq_iff_of_empty _ M).1
    ((R.exists_plainSphere x ε).choose_spec.choose_spec.1.trans hM.symm)))

theorem extendAdjacency_neg (i : Fin (n + 1)) (x : extendLabel R i.castSucc) :
    extendAdjacency R i x (-1) = (extendAdjacency R i x 1).reverse := by
  induction i using Fin.cases with
  | zero =>
    obtain ⟨M, N, hM, hN, h⟩ := R.sphere_neg x
    exact (extendAdjacency_zero hN).trans ((congrArg (fun K => raiseClass (.mk K)) h).trans
      ((raiseClass_reverse (.mk M.complex)).trans
        (congrArg Class.reverse (extendAdjacency_zero hM).symm)))
  | succ i =>
    exact (congrArg raiseClass (R.boundary.adjacency_neg i x)).trans (raiseClass_reverse _)

theorem isModelledAt_extendAdjacency_iff {v : ℕ} {K : StratifiedComplex R.boundary.Label c} :
    IsModelledAt (extendAdjacency R) (raise K) v ↔ IsModelledAt R.boundary.adjacency K v :=
  isModelledAt_raise_iff (L := extendLabel R) (fun _ _ _ _ => raiseClass_injective.eq_iff.symm)
    extendAdjacency_neg

variable (R) in
/-- The defect data with the labels and spheres of `R`. -/
def extend : DefectData.{0} (n + 1) where
  Label := extendLabel R
  adjacency := extendAdjacency R
  adjacency_neg := extendAdjacency_neg
  exists_isDefectSphere i x ε := by
    induction i using Fin.cases with
    | zero =>
      obtain ⟨M, o, hM, he⟩ := R.exists_plainSphere x ε
      exact ⟨raise (L := extendLabel R) M.complex, (extendAdjacency_zero hM).symm, fun v hv =>
        isModelledAt_extendAdjacency_iff.2 ((closedPart M).2 v (faces_raise.subset hv)), o,
        equivalent_underlying_raise_iff.2 he⟩
    | succ i =>
      obtain ⟨S, hS, h, o, he⟩ := R.boundary.exists_isDefectSphere i x ε
      exact ⟨raise (L := extendLabel R) S, (congrArg (raiseClass (L := extendLabel R)) hS :),
        fun v hv => isModelledAt_extendAdjacency_iff.2 (h v (faces_raise.subset hv)), o,
        equivalent_underlying_raise_iff.2 he⟩

theorem defectData_ext {D D' : DefectData.{0} n} (hL : D.Label = D'.Label)
    (ha : HEq D.adjacency D'.adjacency) : D = D' := by
  obtain ⟨L, a, _, _⟩ := D
  obtain ⟨L', a', _, _⟩ := D'
  obtain rfl : L = L' := hL
  obtain rfl : a = a' := eq_of_heq ha
  rfl

theorem recursiveData_ext {R R' : RecursiveData n} (hb : R.boundary = R'.boundary)
    (hP : R.Point = R'.Point) (h : HEq (HasSphere R) (HasSphere R')) : R = R' := by
  obtain ⟨B, P, f, hf, _⟩ := R
  obtain ⟨B', P', f', _, _⟩ := R'
  obtain rfl : B = B' := hb
  obtain rfl : P = P' := hP
  obtain rfl : f = f' := funext fun x => funext fun ε => by
    obtain ⟨M, o, hM, -⟩ := hf x ε
    obtain ⟨N, hN, hK⟩ := (congrFun (congrFun (congrFun (eq_of_heq h) x) ε) M.complex).mp
      ⟨M, hM, rfl⟩
    exact hM.symm.trans (((toHom_eq_iff_of_empty M N).2
      (hK ▸ equivalence_equivalent.refl _)).trans hN)
  rfl

theorem restrict_surjective :
    Function.Surjective (restrict : DefectData.{0} (n + 1) → RecursiveData n) := by
  intro R
  have ha : (tail (extend R)).adjacency = R.boundary.adjacency := by
    funext i y ε
    obtain ⟨S, hS⟩ := (R.boundary.adjacency i y ε).exists_rep
    exact ((mk_eq_mk_tailSphere_iff (extend R)).2
      (congrArg (raiseClass (L := extendLabel R)) hS :)).symm.trans hS
  refine ⟨extend R, recursiveData_ext (defectData_ext rfl (heq_of_eq ha)) rfl (heq_of_eq ?_)⟩
  funext x ε K
  refine propext ⟨?_, ?_⟩
  · rintro ⟨M, hM, rfl⟩
    obtain ⟨N, o, hN, -⟩ := R.exists_plainSphere x ε
    refine ⟨closedBordism ⟨M.complex, fun v hv => ha ▸ (closedPart M).2 v hv⟩, Eq.trans
      ((toHom_eq_iff_of_empty _ N).2 (class_mk_eq_mk_iff.1 ?_)) hN, rfl⟩
    exact raiseClass_injective (L := extendLabel R) (a₁ := .mk M.complex)
      ((toHom_eq_sphere_iff.1 hM).trans (extendAdjacency_zero hN))
  · rintro ⟨M, hM, rfl⟩
    exact ⟨closedBordism ⟨M.complex, fun v hv => ha.symm ▸ (closedPart M).2 v hv⟩,
      toHom_eq_sphere_iff.2 (extendAdjacency_zero hM).symm, rfl⟩

end Surjective

/-- Taking defect data apart gives all data in the recursive form, each exactly once. -/
theorem restrict_bijective :
    Function.Bijective (restrict : DefectData.{0} (n + 1) → RecursiveData n) :=
  ⟨restrict_injective, restrict_surjective⟩

end DefectTQFT.DefectDataSanity

end
