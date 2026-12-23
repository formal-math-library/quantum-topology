import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.MooreOfHomotopy
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.ProductDiagrams
import Canon.Lemmas.DerivedGeometry.SimplicialModules.WeakEquivalenceUnit
import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence

/-!
# Weak equivalences of simplicial algebras are bijective on homology

In a simplicial abelian group the projection of the Dold-Kan correspondence moves a cycle of the
alternating face sums by a boundary to a simplex without faces, and such a simplex is a boundary
exactly when it is null.  So Moore equivalences are bijective on homology, and in particular so is
a map of simplicial algebras that is a homotopy equivalence of the underlying Kan complexes.

## Main results

* `DerivedGeometry.IsMooreEquivalence.isTotalEquiv`
* `DerivedGeometry.isHomologyEquivAlgebraHom_of_weakEquivalence`
-/

universe u

open CategoryTheory Simplicial Opposite AlgebraicTopology AlgebraicTopology.DoldKan DirectSum

namespace DerivedGeometry

section Groups

variable {X Y : SimplicialObject AddCommGrpCat.{u}} {n : ℕ}

theorem objD_eq_δ_zero {y : X _⦋n + 1⦌} (hy : ∀ j, j ≠ 0 → X.δ j y = 0) :
    AlternatingFaceMapComplex.objD X n y = X.δ 0 y := by
  let e : (X _⦋n + 1⦌ ⟶ X _⦋n⦌) →+ X _⦋n⦌ :=
    AddMonoidHom.mk' (fun φ => φ y) fun _ _ => rfl
  change e (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • X.δ i) = _
  rw [map_sum, Finset.sum_eq_single 0 (fun i _ hi => by
    rw [map_zsmul]; exact (congrArg _ (hy i hi)).trans (zsmul_zero _))
    (fun h => absurd (Finset.mem_univ _) h), map_zsmul]
  exact (congrArg (· • e (X.δ 0)) (pow_zero _)).trans (one_zsmul _)

theorem IsMooreNull.exists_objD {x : X _⦋n⦌} (h : IsMooreNull x) :
    ∃ w, AlternatingFaceMapComplex.objD X n w = x := by
  obtain ⟨y, hy₀, hy⟩ := h
  exact ⟨y, (objD_eq_δ_zero hy).trans hy₀⟩

theorem HasNoFaces.objD_eq_zero {x : X _⦋n + 1⦌} (h : HasNoFaces x) :
    AlternatingFaceMapComplex.objD X n x = 0 :=
  (objD_eq_δ_zero fun j _ => h j).trans (h 0)

/-- The projection kills every face but the zeroth. -/
theorem δ_PInfty_eq_zero (x : X _⦋n + 1⦌) {j : Fin (n + 2)} (hj : j ≠ 0) :
    X.δ j ((PInfty : AlternatingFaceMapComplex.obj X ⟶ _).f (n + 1) x) = 0 := by
  obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hj
  exact ConcreteCategory.congr_hom (HigherFacesVanish.of_P (X := X) (n + 1) n l (by omega)) x

theorem objD_PInfty (x : X _⦋n + 1⦌) :
    AlternatingFaceMapComplex.objD X n
        ((PInfty : AlternatingFaceMapComplex.obj X ⟶ _).f (n + 1) x) =
      (PInfty : AlternatingFaceMapComplex.obj X ⟶ _).f n
        (AlternatingFaceMapComplex.objD X n x) := by
  have h := (PInfty : AlternatingFaceMapComplex.obj X ⟶ _).comm (n + 1) n
  rw [AlternatingFaceMapComplex.obj_d_eq] at h
  exact ConcreteCategory.congr_hom h x

/-- The projection fixes a simplex without faces. -/
theorem PInfty_apply_of_hasNoFaces {x : X _⦋n⦌} (hx : HasNoFaces x) :
    (PInfty : AlternatingFaceMapComplex.obj X ⟶ _).f n x = x := by
  cases n with
  | zero => exact ConcreteCategory.congr_hom PInfty_f_0 _
  | succ m =>
    let φ : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ X _⦋m + 1⦌ :=
      AddCommGrpCat.ofHom ((zmultiplesHom _ x).comp AddEquiv.ulift.toAddMonoidHom)
    have hv : HigherFacesVanish (m + 1) φ := fun j _ =>
      ConcreteCategory.hom_ext _ _ fun t =>
        (map_zsmul (X.δ j.succ).hom t.down x).trans
          ((congrArg (t.down • ·) (hx j.succ)).trans (zsmul_zero _))
    have h := ConcreteCategory.congr_hom hv.comp_P_eq_self (ULift.up 1)
    rw [PInfty_f]
    exact ((congrArg (ConcreteCategory.hom ((P (X := X) (m + 1)).f (m + 1)))
      (one_zsmul x).symm).trans h).trans (one_zsmul x)

/-- A simplex without faces is null when it is a boundary. -/
theorem isMooreNull_of_objD {x : X _⦋n⦌} (hx : HasNoFaces x) {w : X _⦋n + 1⦌}
    (hw : AlternatingFaceMapComplex.objD X n w = x) : IsMooreNull x := by
  refine ⟨(PInfty : AlternatingFaceMapComplex.obj X ⟶ _).f (n + 1) w, ?_,
    fun j hj => δ_PInfty_eq_zero w hj⟩
  rw [← objD_eq_δ_zero fun j hj => δ_PInfty_eq_zero w hj, objD_PInfty, hw,
    PInfty_apply_of_hasNoFaces hx]

/-- A cycle differs from a simplex without faces by a boundary. -/
theorem exists_hasNoFaces_of_cycle {x : X _⦋n⦌}
    (hx : ∀ m (h : n = m + 1), AlternatingFaceMapComplex.objD X m (h ▸ x) = 0) :
    ∃ x', HasNoFaces x' ∧ ∃ w, AlternatingFaceMapComplex.objD X n w = x' - x := by
  cases n with
  | zero => exact ⟨x, trivial, 0, (map_zero _).trans (sub_self x).symm⟩
  | succ m =>
    have hd : AlternatingFaceMapComplex.objD X m x = 0 := hx m rfl
    refine ⟨(PInfty : AlternatingFaceMapComplex.obj X ⟶ _).f (m + 1) x, fun j => ?_,
      (homotopyPInftyToId X).hom (m + 1) (m + 2) x, ?_⟩
    · by_cases hj : j = 0
      · subst hj
        rw [← objD_eq_δ_zero fun i hi => δ_PInfty_eq_zero x hi, objD_PInfty, hd, map_zero]
      · exact δ_PInfty_eq_zero x hj
    · have h := (homotopyPInftyToId X).comm (m + 1)
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
        AlternatingFaceMapComplex.obj_d_eq, AlternatingFaceMapComplex.obj_d_eq] at h
      have h' := ConcreteCategory.congr_hom h x
      change (show X _⦋m + 1⦌ from (PInfty : AlternatingFaceMapComplex.obj X ⟶ _).f (m + 1) x) =
        (show X _⦋m + 1⦌ from
          (homotopyPInftyToId X).hom m (m + 1) (AlternatingFaceMapComplex.objD X m x)) +
          AlternatingFaceMapComplex.objD X (m + 1) ((homotopyPInftyToId X).hom (m + 1) (m + 2) x) +
            x at h'
      rw [hd, map_zero, zero_add] at h'
      exact (eq_sub_of_add_eq h'.symm)

theorem map_objD (f : X ⟶ Y) (x : X _⦋n + 1⦌) :
    f.app (op ⦋n⦌) (AlternatingFaceMapComplex.objD X n x) =
      AlternatingFaceMapComplex.objD Y n (f.app (op ⦋n + 1⦌) x) := by
  have h := ((alternatingFaceMapComplex AddCommGrpCat.{u}).map f).comm (n + 1) n
  change f.app (op ⦋n + 1⦌) ≫ (AlternatingFaceMapComplex.obj Y).d (n + 1) n =
    (AlternatingFaceMapComplex.obj X).d (n + 1) n ≫ f.app (op ⦋n⦌) at h
  rw [AlternatingFaceMapComplex.obj_d_eq, AlternatingFaceMapComplex.obj_d_eq] at h
  exact (ConcreteCategory.congr_hom h x).symm

/-- A Moore equivalence detects the boundaries among the cycles. -/
theorem IsMooreEquivalence.exists_objD_of_map {f : X ⟶ Y} (hf : IsMooreEquivalence f)
    {x : X _⦋n⦌} (hx : ∀ m (h : n = m + 1), AlternatingFaceMapComplex.objD X m (h ▸ x) = 0)
    {z : Y _⦋n + 1⦌} (hz : AlternatingFaceMapComplex.objD Y n z = f.app _ x) :
    ∃ w, AlternatingFaceMapComplex.objD X n w = x := by
  obtain ⟨x', hx', w, hw⟩ := exists_hasNoFaces_of_cycle hx
  have hnull : IsMooreNull (f.app _ x') := isMooreNull_of_objD (hx'.map f) (w := z + f.app _ w)
    (by rw [map_add, hz, ← map_objD, hw, map_sub, add_sub_cancel])
  obtain ⟨v, hv⟩ := (hf.injective x' hx' hnull).exists_objD
  exact ⟨v - w, by rw [map_sub, hv, hw, sub_sub_cancel]⟩

/-- A Moore equivalence meets every class of cycles. -/
theorem IsMooreEquivalence.exists_cycle_preimage {f : X ⟶ Y} (hf : IsMooreEquivalence f)
    {y : Y _⦋n⦌} (hy : ∀ m (h : n = m + 1), AlternatingFaceMapComplex.objD Y m (h ▸ y) = 0) :
    ∃ x : X _⦋n⦌, (∀ m (h : n = m + 1), AlternatingFaceMapComplex.objD X m (h ▸ x) = 0) ∧
      ∃ z, AlternatingFaceMapComplex.objD Y n z = f.app _ x - y := by
  obtain ⟨y', hy', w, hw⟩ := exists_hasNoFaces_of_cycle hy
  obtain ⟨x, hx, h⟩ := hf.surjective y' hy'
  obtain ⟨v, hv⟩ := h.exists_objD
  refine ⟨x, fun m h => ?_, w - v, by rw [map_sub, hw, hv]; abel⟩
  subst h
  exact hx.objD_eq_zero

end Groups

open SimplicialDifferential

variable {A : SimplicialObject CommRingCat.{u}}
  {K L : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}

/-- **A Moore equivalence of simplicial modules is bijective on homology.** -/
theorem IsMooreEquivalence.isTotalEquiv {f : K ⟶ L}
    (hf : IsMooreEquivalence ((PresheafOfModules.toPresheaf _).map f)) : IsTotalEquiv f 0 0 := by
  have hd : ∀ (M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))
      (x : ⨁ p : ℕ, M.obj (op ⦋p⦌)) (p : ℕ),
      totalMap M 0 x p = AlternatingFaceMapComplex.objD M.presheaf p (x (p + 1)) := fun M x p => by
    rw [totalMap_apply, faceSum_eq_objD]
    exact (congrArg (· + _) (zsmul_zero _)).trans (zero_add _)
  have hof : ∀ (M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) (p : ℕ)
      (w : M.obj (op ⦋p + 1⦌)),
      totalMap M 0 (DirectSum.of (fun p : ℕ => M.obj (op ⦋p⦌)) (p + 1) w) =
        DirectSum.of (fun p : ℕ => M.obj (op ⦋p⦌)) p
          (AlternatingFaceMapComplex.objD M.presheaf p w) := fun M p w => by
    refine DFinsupp.ext fun q => ?_
    refine (hd M _ q).trans ?_
    rcases eq_or_ne q p with rfl | hq
    · exact (congrArg _ (DirectSum.of_eq_same _ _)).trans
        (DirectSum.of_eq_same (β := fun p : ℕ => M.obj (op ⦋p⦌)) q _).symm
    · exact (congrArg _ (DirectSum.of_eq_of_ne _ _ _ (by omega : q + 1 ≠ p + 1))).trans
        ((map_zero _).trans
          (DirectSum.of_eq_of_ne (β := fun p : ℕ => M.obj (op ⦋p⦌)) _ _ _ hq).symm)
  have hcyc : ∀ (M : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))
      (x : ⨁ p : ℕ, M.obj (op ⦋p⦌)), totalMap M 0 x = 0 → ∀ p, ∀ m (h : p = m + 1),
        AlternatingFaceMapComplex.objD M.presheaf m (h ▸ x p : M.obj (op ⦋m + 1⦌)) = 0 := by
    intro M x hx p m h
    subst h
    rw [← hd M x m, hx]
    rfl
  refine ⟨fun y hy => ?_, fun x hx ⟨z, hz⟩ => ?_⟩
  · classical
    choose x hxc z hz using fun p => hf.exists_cycle_preimage (hcyc L y hy p)
    refine ⟨∑ p ∈ DFinsupp.support y, DirectSum.of (fun p : ℕ => K.obj (op ⦋p⦌)) p (x p), ?_,
      ∑ p ∈ DFinsupp.support y, DirectSum.of (fun p : ℕ => L.obj (op ⦋p⦌)) (p + 1) (z p), ?_⟩
    · refine (map_sum _ _ _).trans (Finset.sum_eq_zero fun p _ => ?_)
      cases p with
      | zero =>
        refine DFinsupp.ext fun q => (hd K _ q).trans ?_
        exact (congrArg _ (DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero q))).trans (map_zero _)
      | succ m =>
        exact (hof K m (x (m + 1))).trans ((congrArg _ (hxc (m + 1) m rfl)).trans (map_zero _))
    · refine (map_sum _ _ _).trans (((Finset.sum_congr rfl fun p _ => ?_).trans
        (Finset.sum_sub_distrib _ _)).trans
          (congrArg₂ (· - ·) (map_sum _ _ _).symm (DirectSum.sum_support_of y)))
      exact (hof L p (z p)).trans ((congrArg _ (hz p)).trans ((map_sub _ _ _).trans
        (congrArg₂ (· - ·) (DirectSum.map_of (α := fun p : ℕ => K.obj (op ⦋p⦌))
          (β := fun p : ℕ => L.obj (op ⦋p⦌))
          (fun p => (f.app (op ⦋p⦌)).hom.toAddMonoidHom) p (x p)).symm rfl)))
  · classical
    have hw : ∀ p, ∃ w, AlternatingFaceMapComplex.objD K.presheaf p w = x p := fun p =>
      hf.exists_objD_of_map (hcyc K x hx p) (z := z (p + 1))
        (((hd L z p).symm.trans (congrArg (fun v => v p) hz)).trans (totalHom_apply K f x p))
    choose w hw using hw
    refine ⟨∑ p ∈ DFinsupp.support x, DirectSum.of (fun p : ℕ => K.obj (op ⦋p⦌)) (p + 1) (w p), ?_⟩
    exact (map_sum _ _ _).trans
      ((Finset.sum_congr rfl fun p _ => (hof K p (w p)).trans (congrArg _ (hw p))).trans
        (DirectSum.sum_support_of x))

open SimplicialModuleTuple

/-- **Maps of simplicial algebras that are homotopy equivalences of Kan complexes of tuples are
bijective on homology.** -/
theorem isHomologyEquivAlgebraHom_of_weakEquivalence {k : Type u} [CommRing k]
    {A B : SimplicialObject (CommAlgCat.{u} k)} {φ : A ⟶ B}
    (hφ : (ProductDiagram.weakEquivalences k).inverseImage
      (ProductDiagram.ofSimplicialAlgebra k) φ) : IsHomologyEquivAlgebraHom φ := by
  have h₁ : IsMooreEquivalence (Functor.whiskerRight φ (tupleGroup 1)) :=
    .of_isHomotopyEquivalence (hφ (op ⟨1⟩))
  let ev : ∀ C : SimplicialObject (CommAlgCat.{u} k),
      (C ⋙ tupleGroup 1) ⟶ C ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat ⋙
        forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat := fun C =>
    { app := fun d => AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (fun v : Fin 1 → C.obj d => v 0) fun _ _ => rfl) }
  let inc : ∀ C : SimplicialObject (CommAlgCat.{u} k),
      (C ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat ⋙ forget₂ CommRingCat RingCat ⋙
        forget₂ RingCat AddCommGrpCat) ⟶ C ⋙ tupleGroup 1 := fun C =>
    { app := fun d => AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (fun a : C.obj d => fun _ : Fin 1 => a) fun _ _ => rfl) }
  have h₂ : IsMooreEquivalence (inc A ≫ Functor.whiskerRight φ (tupleGroup 1) ≫ ev B) :=
    (IsMooreEquivalence.of_bijective fun d => ⟨fun a b h => congrFun h 0,
      fun v => ⟨(show Fin 1 → A.obj d from v) 0,
        funext fun i => congrArg (show Fin 1 → A.obj d from v) (Subsingleton.elim _ _)⟩⟩).comp
      (h₁.comp (IsMooreEquivalence.of_bijective fun d => ⟨fun v w h => funext fun i => by
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact h, fun a => ⟨fun _ => a, rfl⟩⟩))
  refine IsMooreEquivalence.isTotalEquiv ((congrArg IsMooreEquivalence ?_).mp h₂)
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun a => ?_)
  exact (mul_one (show B.obj d from φ.app d a)).symm

end DerivedGeometry
