/-
A∞ modules from differential graded modules and retractions up to homotopy.
-/
import Canon.Lemmas.FieldTheoryResults.BlobAction.Pairing
import Canon.Lemmas.FieldTheoryResults.BlobAction.TransferIdentity
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Transfer of a module structure along a retraction up to homotopy

Let the differential graded algebra `A` act strictly on a complex `M` and let `B` be a retract of
`M`, by `i` and `r`, with a homotopy from `r ≫ i` to the identity.  Then `A` acts on `B` up to
coherent homotopy: the action `A ◁ i ≫ act ≫ r` is associative up to homotopy and is the first
operation of an A∞ module.

## Main definitions

* `FieldTheoryResults.BlobAction.transferredAction`: the action on `B`.
* `FieldTheoryResults.BlobAction.associatorHomotopy`: its associativity up to homotopy.

## Main results

* `FieldTheoryResults.BlobAction.exists_aInfinityModule_of_retraction`: the A∞ module on `B`.
-/

open CategoryTheory MonoidalCategory DirectSum ChainFactorization
open scoped MonObj

universe u

noncomputable section

namespace FieldTheoryResults.BlobAction

variable {R : Type u} [CommRing R] {A : Mon (ChainComplex (ModuleCat.{u} R) ℕ)}
  {B M : ChainComplex (ModuleCat.{u} R) ℕ}

/-- The action on a retract of a module. -/
def transferredAction (act : A.X ⊗ M ⟶ M) (i : B ⟶ M) (r : M ⟶ B) : A.X ⊗ B ⟶ B :=
  A.X ◁ i ≫ act ≫ r

/-- The transferred action on homogeneous elements. -/
theorem pairing_transferredAction (act : A.X ⊗ M ⟶ M) (i : B ⟶ M) (r : M ⟶ B) {p q n : ℕ}
    (h : p + q = n) (x : A.X.X p) (y : B.X q) :
    pairing (transferredAction act i r) h x y = r.f n (pairing act h x (i.f q y)) := by
  rw [transferredAction, pairing_whiskerLeft, pairing_comp]

/-- Acting twice through the retract is homotopic to acting with the product. -/
def associatorHomotopy (act : A.X ⊗ M ⟶ M) (hact : μ[A.X] ▷ M ≫ act =
      (α_ A.X A.X M).hom ≫ A.X ◁ act ≫ act) {i : B ⟶ M} {r : M ⟶ B}
    (h : Homotopy (r ≫ i) (𝟙 M)) :
    Homotopy (μ[A.X] ▷ B ≫ transferredAction act i r)
      ((α_ _ _ _).hom ≫ A.X ◁ transferredAction act i r ≫ transferredAction act i r) :=
  (Homotopy.ofEq (by
    simp only [transferredAction]
    rw [← whisker_exchange_assoc, reassoc_of% hact, associator_naturality_right_assoc]
    rw [show HomologicalComplex.mapBifunctorMap (𝟙 A.X) (𝟙 M) (curriedTensor (ModuleCat.{u} R))
      (.down ℕ) = A.X ◁ 𝟙 M from rfl]
    simp only [MonoidalCategory.whiskerLeft_id, Category.assoc,
      MonoidalCategory.whiskerLeft_comp]
    erw [Category.id_comp])).trans <|
  ((((HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 A.X) h
    (curriedTensor (ModuleCat.{u} R)) (.down ℕ)).symm.compRight (act ≫ r)).compLeft
      ((α_ _ _ _).hom ≫ A.X ◁ (A.X ◁ i ≫ act)))).trans <|
  Homotopy.ofEq (by
    show ((α_ _ _ _).hom ≫ A.X ◁ (A.X ◁ i ≫ act)) ≫ A.X ◁ (r ≫ i) ≫ act ≫ r = _
    simp only [transferredAction, MonoidalCategory.whiskerLeft_comp, Category.assoc])

/-- The map of graded modules of a chain map. -/
def totalMap {X Y : ChainComplex (ModuleCat.{u} R) ℕ} (f : X ⟶ Y) :
    totalModule X →ₗ[R] totalModule Y :=
  DirectSum.lmap fun p => (f.f p).hom

/-- The map of a chain map on a homogeneous element. -/
theorem totalMap_lof {X Y : ChainComplex (ModuleCat.{u} R) ℕ} (f : X ⟶ Y) {p : ℕ} (x : X.X p) :
    totalMap f (lof R ℕ (fun p => X.X p) p x) = lof R ℕ (fun p => Y.X p) p (f.f p x) := by
  simp [totalMap]

/-- A chain map commutes with the differentials of the graded modules. -/
theorem totalD_totalMap {X Y : ChainComplex (ModuleCat.{u} R) ℕ} (f : X ⟶ Y)
    (x : totalModule X) : totalD Y (totalMap f x) = totalMap f (totalD X x) := by
  suffices e : totalD Y ∘ₗ totalMap f = totalMap f ∘ₗ totalD X from congr($e x)
  refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, totalMap_lof, totalD_lof]
  exact congrArg _ congr(ModuleCat.Hom.hom $(f.comm p (p - 1)) z)

/-- The map of degree one of a homotopy. -/
def totalHomotopy {f g : M ⟶ M} (h : Homotopy f g) : totalModule M →ₗ[R] totalModule M :=
  DirectSum.toModule R ℕ _ fun p =>
    DirectSum.lof R ℕ (fun p => M.X p) (p + 1) ∘ₗ (h.hom p (p + 1)).hom

/-- The map of a homotopy on a homogeneous element. -/
theorem totalHomotopy_lof {f g : M ⟶ M} (h : Homotopy f g) {p : ℕ} (z : M.X p) :
    totalHomotopy h (lof R ℕ (fun p => M.X p) p z) =
      lof R ℕ (fun p => M.X p) (p + 1) (h.hom p (p + 1) z) := by
  simp [totalHomotopy, DirectSum.toModule_lof]

/-- The identity of a homotopy on graded modules. -/
theorem totalD_totalHomotopy {f g : M ⟶ M} (h : Homotopy f g) (z : totalModule M) :
    totalD M (totalHomotopy h z) =
      totalMap f z - totalMap g z - totalHomotopy h (totalD M z) := by
  suffices e : totalD M ∘ₗ totalHomotopy h =
      totalMap f - totalMap g - totalHomotopy h ∘ₗ totalD M from congr($e z)
  refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun w => ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, totalHomotopy_lof, totalD_lof,
    totalMap_lof]
  rw [show p + 1 - 1 = p from rfl]
  have e := congr(ModuleCat.Hom.hom $(h.comm p) w)
  rcases p with _ | p
  · rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex] at e
    rw [show (M.d 0 (0 - 1)).hom w = 0 by rw [M.shape 0 (0 - 1) (by simp)]; rfl]
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply,
      zero_add] at e
    rw [e]
    simp
  · rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at e
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply,
      LinearMap.comp_apply] at e
    rw [e]
    simp only [map_add]
    rw [show p + 1 - 1 = p from rfl]
    abel

variable (act : A.X ⊗ M ⟶ M) (hact : μ[A.X] ▷ M ≫ act = (α_ A.X A.X M).hom ≫ A.X ◁ act ≫ act)
  {i : B ⟶ M} {r : M ⟶ B} (h : Homotopy (r ≫ i) (𝟙 M))

include hact h in
/-- The data of the transfer, on graded modules. -/
def transferData : TransferData R (totalModule A.X) (totalModule B) (totalModule M) where
  dA := totalD A.X
  dB := totalD B
  dM := totalD M
  parity := parity A.X
  mul := totalMul A
  act := totalPairing act
  incl := totalMap i
  retr := totalMap r
  htpy := totalHomotopy h
  parity_dA a := by
    suffices e : parity A.X ∘ₗ totalD A.X = -(totalD A.X ∘ₗ parity A.X) from congr($e a)
    refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, totalD_lof, parity_lof, map_smul]
    rcases p with _ | p
    · simp
    · simp [pow_succ]
  parity_mul a b := by
    suffices e : (totalMul A).compr₂ (parity A.X) =
        ((totalMul A).compl₂ (parity A.X)) ∘ₗ parity A.X from congr($e a b)
    refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun x =>
      DirectSum.linearMap_ext R fun q => LinearMap.ext fun y => ?_
    simp only [LinearMap.comp_apply, LinearMap.compr₂_apply, LinearMap.compl₂_apply, parity_lof,
      map_smul, LinearMap.smul_apply, totalMul_eq_totalPairing, totalPairing_lof _ rfl,
      smul_smul, ← pow_add]
  act_mul a b z := by
    suffices e : (totalMul A).compr₂ (totalPairing act) =
        ((LinearMap.llcomp R _ _ _).flip.comp (totalPairing act)).flip ∘ₗ totalPairing act from
      congr($e a b z)
    refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun x =>
      DirectSum.linearMap_ext R fun q => LinearMap.ext fun y =>
        DirectSum.linearMap_ext R fun s => LinearMap.ext fun w => ?_
    simp only [LinearMap.comp_apply, LinearMap.compr₂_apply, LinearMap.flip_apply,
      LinearMap.llcomp_apply, totalMul_eq_totalPairing, totalPairing_lof _ rfl]
    rw [(module_assoc_iff _ act).1 hact rfl (add_assoc p q s).symm x y w]
    exact (totalPairing_lof act (add_assoc p q s).symm x _).symm.trans (totalPairing_lof act rfl x _)
  dM_act := totalD_totalPairing act
  dM_incl := totalD_totalMap i
  dB_retr := totalD_totalMap r
  dM_htpy z := by
    rw [totalD_totalHomotopy h]
    congr 2
    · suffices e : totalMap (r ≫ i) = totalMap i ∘ₗ totalMap r from congr($e z)
      refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun w => ?_
      simp [totalMap]
    · suffices e : totalMap (𝟙 M) = LinearMap.id from congr($e z)
      refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun w => ?_
      simp [totalMap]

include hact h in
/-- A nested operation of homogeneous inputs is homogeneous. -/
theorem nested_mem_range (n : ℕ) (p : ℕ → ℕ) (a : ℕ → totalModule A.X)
    (ha : ∀ l, a l ∈ LinearMap.range (lof R ℕ (fun q => A.X.X q) (p l))) (b : ℕ) (y : B.X b) :
    (transferData act hact h).nested n a (lof R ℕ (fun q => B.X q) b y) ∈
      LinearMap.range (lof R ℕ (fun q => M.X q) (TransferData.degreeSum p (n + 1) + b + n)) := by
  induction n generalizing p a with
  | zero =>
    obtain ⟨x, hx⟩ := ha 0
    rw [show TransferData.degreeSum p (0 + 1) = p 0 by simp [TransferData.degreeSum]]
    refine ⟨pairing act rfl x (i.f b y), ?_⟩
    show _ = totalPairing act (a 0) (totalMap i _)
    rw [← hx, totalMap_lof, totalPairing_lof act rfl]
    rfl
  | succ n ih =>
    obtain ⟨x, hx⟩ := ha 0
    obtain ⟨z, hz⟩ := ih (fun l => p (l + 1)) (fun l => a (l + 1)) fun l => ha (l + 1)
    have e : p 0 + (TransferData.degreeSum (fun l => p (l + 1)) (n + 1) + b + n + 1) =
        TransferData.degreeSum p (n + 1 + 1) + b + (n + 1) := by
      rw [TransferData.degreeSum_succ p (n + 1)]
      omega
    refine ⟨(-1 : R) ^ ((n + 1) * p 0) • pairing act e x
      (h.hom _ (TransferData.degreeSum (fun l => p (l + 1)) (n + 1) + b + n + 1) z), ?_⟩
    simp only [TransferData.nested, LinearMap.comp_apply]
    rw [← hz,
      (transferData act hact h).twist_apply (a := a 0) (p := p 0) (by
        rw [← hx]; exact parity_lof x) (n + 1), ← hx]
    simp only [transferData, totalHomotopy_lof, map_smul, LinearMap.smul_apply,
      totalPairing_lof act e]

/-- A finite tuple continued by zero. -/
def extendTuple {V : Type u} [AddCommGroup V] {j : ℕ} (v : Fin j → V) (l : ℕ) : V :=
  if hl : l < j then v ⟨l, hl⟩ else 0

/-- The nested operations as multilinear maps. -/
def nestedMultilinear {A B M : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup M] [Module R M] (D : TransferData R A B M) :
    ∀ n : ℕ, MultilinearMap R (fun _ : Fin (n + 1) => A) (B →ₗ[R] M)
  | 0 => MultilinearMap.ofSubsingleton R A (B →ₗ[R] M) (0 : Fin 1)
      ((LinearMap.lcomp R M D.incl) ∘ₗ D.act)
  | n + 1 => LinearMap.uncurryLeft (M := fun _ : Fin (n + 2) => A)
      { toFun := fun x => (LinearMap.llcomp R B M M (D.act (D.twist (n + 1) x) ∘ₗ
          D.htpy)).compMultilinearMap (nestedMultilinear D n)
        map_add' := fun x x' => by ext; simp
        map_smul' := fun c x => by ext; simp }

/-- The multilinear maps are the nested operations. -/
theorem nestedMultilinear_apply {A B M : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup M] [Module R M] (D : TransferData R A B M) (n : ℕ)
    (v : Fin (n + 1) → A) (a : ℕ → A) (hv : ∀ l, v l = a l) :
    nestedMultilinear D n v = D.nested n a := by
  induction n generalizing a with
  | zero =>
    show D.act (v 0) ∘ₗ D.incl = _
    rw [hv]
    rfl
  | succ n ih =>
    show (D.act (D.twist (n + 1) (v 0)) ∘ₗ D.htpy) ∘ₗ nestedMultilinear D n (Fin.tail v) = _
    rw [hv, ih (Fin.tail v) (fun l => a (l + 1)) fun l => hv l.succ]
    rfl

/-- The transferred operations as multilinear maps. -/
def operationMultilinear {A B M : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup M] [Module R M] (D : TransferData R A B M) :
    ∀ j : ℕ, MultilinearMap R (fun _ : Fin j => A) (B →ₗ[R] B)
  | 0 => MultilinearMap.constOfIsEmpty R _ D.dB
  | n + 1 => (LinearMap.llcomp R B M B D.retr).compMultilinearMap (nestedMultilinear D n)

/-- The multilinear maps are the operations. -/
theorem operationMultilinear_apply {A B M : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup M] [Module R M] (D : TransferData R A B M) (j : ℕ)
    (v : Fin j → A) (a : ℕ → A) (hv : ∀ l, v l = a l) :
    operationMultilinear D j v = D.operation j a := by
  cases j with
  | zero => rfl
  | succ n => exact congrArg (D.retr ∘ₗ ·) (nestedMultilinear_apply D n v a hv)

include hact h in
/-- The transferred operations form an A∞ module. -/
def transferredModule : AInfinityModule A B where
  op := operationMultilinear (transferData act hact h)
  degree j p x b y := by
    let a' := fun l => extendTuple (fun k : Fin j => lof R ℕ (fun q => A.X.X q) (p k) (x k)) l
    let p' := fun l => if hl : l < j then p ⟨l, hl⟩ else 0
    rw [operationMultilinear_apply _ j _ a' fun l => by simp [a', extendTuple]]
    cases j with
    | zero =>
      rw [show ∑ l, p l + b + 0 - 1 = b - 1 by simp]
      refine ⟨(B.d b (b - 1)).hom y, ?_⟩
      show _ = totalD B _
      rw [totalD_lof]
    | succ n =>
      obtain ⟨z, hz⟩ := nested_mem_range act hact h n p' a' (fun l => by
        by_cases hl : l < n + 1
        · rw [show p' l = p ⟨l, hl⟩ from dif_pos hl,
            show a' l = lof R ℕ (fun q => A.X.X q) (p ⟨l, hl⟩) (x ⟨l, hl⟩) from dif_pos hl]
          exact ⟨_, rfl⟩
        · simp only [a', extendTuple, dif_neg hl]
          exact ⟨0, map_zero _⟩) b y
      have e : TransferData.degreeSum p' (n + 1) + b + n = ∑ l, p l + b + (n + 1) - 1 := by
        rw [TransferData.degreeSum, Finset.sum_range]
        simp only [p', dif_pos (Fin.is_lt _), Fin.eta]
        omega
      rw [TransferData.operation, LinearMap.comp_apply, ← hz]
      show totalMap r _ ∈ _
      rw [totalMap_lof, ← e]
      exact LinearMap.mem_range_self _ _
  op_zero := rfl
  relation j p a ha y := by
    let a' := fun l => extendTuple a l
    let p' := fun l => if hl : l < j + 1 then p ⟨l, hl⟩ else 0
    have hpar : ∀ l, (transferData act hact h).parity (a' l) = (-1 : R) ^ p' l • a' l := fun l => by
      by_cases hl : l < j + 1
      · obtain ⟨x, hx⟩ := ha ⟨l, hl⟩
        simp only [a', p', extendTuple, dif_pos hl, ← hx]
        exact parity_lof x
      · simp only [a', p', extendTuple, dif_neg hl]
        simp
    refine Eq.trans ?_ ((transferData act hact h).operation_relation j p' a' hpar y)
    have hdeg : ∀ s ≤ j + 1, TransferData.degreeSum p' s =
        ∑ l ∈ Finset.univ.filter (fun l : Fin (j + 1) => (l : ℕ) < s), p l := fun s hs => by
      refine (Finset.sum_bij (fun (l : Fin (j + 1)) _ => (l : ℕ)) (fun l hl => ?_)
        (fun l _ l' _ e => Fin.ext e) (fun l hl => ?_) fun (l : Fin (j + 1)) _ => by
          simp only [p', dif_pos l.isLt, Fin.eta]).symm
      · simpa using (Finset.mem_filter.1 hl).2
      · have hl' := Finset.mem_range.1 hl
        exact ⟨⟨l, by omega⟩, by simpa using hl', rfl⟩
    rw [Finset.sum_range, Finset.sum_range, Finset.sum_range]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_
      have hs := s.isLt
      rw [hdeg s (by omega)]
      congr 1
      rw [operationMultilinear_apply _ _ _ a' (fun l => by
          simp only [a', extendTuple, dif_pos (show (l : ℕ) < j + 1 by omega), Fin.castLE]),
        operationMultilinear_apply _ _ _ (fun l => a' (s + l)) (fun l => by
          simp only [a', extendTuple, dif_pos (show (s : ℕ) + l < j + 1 by omega)])]
    · refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
      rw [hdeg l (by omega)]
      refine congrArg _ ?_
      rw [operationMultilinear_apply _ _ _ (Function.update a' l ((transferData act hact h).dA
        (a' l))) fun k => ?_]
      simp only [Function.update_apply, Fin.ext_iff, a', extendTuple, dif_pos k.isLt,
        dif_pos l.isLt, Fin.eta]
      rfl
    · refine Finset.sum_congr rfl fun l _ => ?_
      refine congrArg _ ?_
      rw [operationMultilinear_apply _ _ _ ((transferData act hact h).contract l a') fun k => ?_]
      have hk := k.isLt
      have hl := l.isLt
      simp only [TransferData.contract, Fin.contractNth, Fin.val_castSucc, a', extendTuple]
      split_ifs <;> first | rfl | omega | skip
      all_goals simp [transferData, Fin.castSucc, Fin.succ, Fin.castAdd, Fin.castLE, *]

include hact h in
/-- **Transfer.**  A retract, up to homotopy, of a strict module is an A∞ module whose first
operation is the transferred action. -/
theorem exists_aInfinityModule_of_retraction :
    ∃ m : AInfinityModule A B, ∀ (p q : ℕ) (a : A.X.X p) (b : B.X q),
      m.op 1 ![lof R ℕ (fun l => A.X.X l) p a] (lof R ℕ (fun l => B.X l) q b) =
        lof R ℕ (fun l => B.X l) (p + q)
          ((transferredAction act i r).f (p + q)
            ((HomologicalComplex.ιTensorObj A.X B p q (p + q) rfl).hom (a ⊗ₜ[R] b))) := by
  refine ⟨transferredModule act hact h, fun p q a b => ?_⟩
  show operationMultilinear (transferData act hact h) 1 _ _ = _
  rw [operationMultilinear_apply _ 1 _ (fun _ => lof R ℕ (fun l => A.X.X l) p a) fun l => by
    fin_cases l; rfl]
  simp only [TransferData.operation, TransferData.nested, LinearMap.comp_apply, transferData]
  rw [totalMap_lof, totalPairing_lof act rfl, totalMap_lof, ← pairing_transferredAction]
  rfl

end FieldTheoryResults.BlobAction

end
