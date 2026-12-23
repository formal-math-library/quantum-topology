import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.CoefficientMap
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.CompactCoefficients
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.PointClass
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Monoid algebras over Eilenberg-MacLane spectra

For a commutative ring `A` and a commutative monoid `M` the Eilenberg-MacLane spectrum `H(A[M])` of
the monoid algebra is the monoid algebra of `M` over the ring spectrum `HA`. The points of the space
`(HA)₀` are the elements of `A`, with the product of `A`.

## Main definitions and results

* `ComplementaryLemmas.LinearSphereRing.ringMap`: the map `HA → HB` of a homomorphism `A → B` of rings.
* `ComplementaryLemmas.LinearSphereRing.pointsEquiv`: the monoid of points of `(HA)₀` is `A`.
* `ComplementaryLemmas.LinearSphereRing.pieceMap`: the maps `π_kHA → π_kHB`, with `pieceMap_add`.
* `ComplementaryLemmas.LinearSphereRing.isMonoidAlgebra`: the ring spectrum `H(A[M])` is `(HA)[M]`.
-/

open CategoryTheory OnePoint FurtherNotions FurtherTheory

noncomputable section

namespace ComplementaryLemmas.LinearSphereRing

open SpectralScheme HomotopyPiece StableConjugation
open LinearSphere (combination)

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {k : ℤ}

/-- The map of ring spectra that applies a homomorphism of rings to the coefficients. -/
def ringMap (g : A →+* B) : linearSphereRing A ⟶ linearSphereRing B where
  hom :=
    { toHom := coefficientMap g.toAddMonoidHom
      f_μ _ _ _ _ _ _ := ext_value fun _ => map_mul g _ _
      f_ι := ext_value fun z =>
        (congrArg g (value_one z)).trans ((map_one g).trans (value_one z).symm) }

/-- The points of the space `(HA)₀` are the elements of `A`, with the product of `A`. -/
def pointsEquiv (A : Type) [CommRing A] : strictPoints.obj (linearSphereRing A) ≃* A where
  toFun f := value (n := 0) f (0 : Fin 0 → ℝ)
  invFun a := combination (fun _ : Fin 1 => a) fun _ => ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))
  left_inv f := ext_value fun z => by
    rw [value_combination, Subsingleton.elim z 0]
    simp
  right_inv a := (value_combination _ _ _).trans (by simp)
  map_mul' f g := congrArg₂ (· * ·)
    (congrArg (fun z : Fin 0 → ℝ => value (n := 0) f z) (Subsingleton.elim _ 0))
    (congrArg (fun z : Fin 0 → ℝ => value (n := 0) g z) (Subsingleton.elim _ 0))

/-- The image of a loop under a homomorphism of the coefficients. -/
def imageLoop (g : A →+ B) {d n : ℕ}
    (p : GenLoop (Fin d) ((linearSphereRing A).obj.X n) ((linearSphereRing A).obj.base n)) :
    GenLoop (Fin d) ((linearSphereRing B).obj.X n) ((linearSphereRing B).obj.base n) :=
  mapLoop (coefficientMap g) p

variable (k) in
/-- The homomorphism `π_kHA → π_kHB` of a homomorphism `A → B` of groups. -/
def pieceMap (g : A →+ B) :
    HomotopyPiece (linearSphereRing A).obj k →+ HomotopyPiece (linearSphereRing B).obj k :=
  classLift (linearSphereRing A).obj.toMatrixGroupSpectrum k
    (fun _ _ hd hn p => ofLoop hd hn (imageLoop g p))
    (fun _ _ _ _ _ _ h => ofLoop_congr _ _
      (h.comp_continuousMap ⟨mapCoefficients g, continuous_mapCoefficients g⟩))
    (fun _ _ _ _ i _ _ => (congrArg (ofLoop _ _) (GenLoop.ext _ _ fun _ =>
      apply_ite (mapCoefficients g) _ _ _)).trans (ofLoop_transAt _ _ i _ _))
    fun _ _ _ _ p => (congrArg (ofLoop _ _) (mapLoop_stabilize (coefficientMap g) p)).trans
      (ofLoop_stabilize _ _ _)

theorem pieceMap_ofLoop (g : A →+ B) {d n : ℕ} (hd : (d : ℤ) = k + n) (hn : (-k).toNat + 2 ≤ n)
    (p : GenLoop (Fin d) ((linearSphereRing A).obj.X n) ((linearSphereRing A).obj.base n)) :
    pieceMap k g (ofLoop hd hn p) = ofLoop hd hn (imageLoop g p) :=
  classLift_naiveClass (X := (linearSphereRing A).obj.toMatrixGroupSpectrum) _ _ _ _ hd hn p

theorem pieceMap_comp (g : A →+ B) (h : B →+ C) (x : HomotopyPiece (linearSphereRing A).obj k) :
    pieceMap k h (pieceMap k g x) = pieceMap k (h.comp g) x := by
  obtain ⟨d, n, hd, hn, p, rfl⟩ := exists_ofLoop x
  rw [pieceMap_ofLoop, pieceMap_ofLoop, pieceMap_ofLoop]
  exact congrArg (ofLoop hd hn) (GenLoop.ext _ _ fun _ => ext_value fun _ => rfl)

theorem pieceMap_id (x : HomotopyPiece (linearSphereRing A).obj k) : pieceMap k (.id A) x = x := by
  obtain ⟨d, n, hd, hn, p, rfl⟩ := exists_ofLoop x
  rw [pieceMap_ofLoop]
  exact congrArg (ofLoop hd hn) (GenLoop.ext _ _ fun _ => ext_value fun _ => rfl)

theorem pieceMap_add (g h : A →+ B) : pieceMap k (g + h) = pieceMap k g + pieceMap k h := by
  ext x
  obtain ⟨d, n, hd, hn, p, rfl⟩ := exists_ofLoop x
  rw [AddMonoidHom.add_apply, pieceMap_ofLoop, pieceMap_ofLoop, pieceMap_ofLoop]
  refine Eq.trans ?_ (naiveClass_sumLoop (A := B) hd hn (imageLoop g p) (imageLoop h p))
  exact congrArg (ofLoop hd hn) (GenLoop.ext _ _ fun _ => ext_value fun _ => rfl)

theorem pieceMap_zero : pieceMap k (0 : A →+ B) = 0 := by
  have h := pieceMap_add (k := k) (0 : A →+ B) 0
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem pieceMap_sum {ι : Type} (s : Finset ι) (g : ι → A →+ B) :
    pieceMap k (∑ i ∈ s, g i) = ∑ i ∈ s, pieceMap k (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact pieceMap_zero
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, pieceMap_add, ih]

/-- The class of the point `a` acts on the homotopy groups like the product with `a`. -/
theorem pointClass_smul (a : A) (x : HomotopyPiece (linearSphereRing A).obj k) :
    pointClass ((pointsEquiv A).symm a) • x = pieceMap k (.mulLeft a) x := by
  obtain ⟨d, n, hd, hn, p, rfl⟩ := exists_ofLoop x
  refine (pointClass_smul_ofLoop _ hd hn p).trans ((congrArg (ofLoop hd hn) ?_).trans
    (pieceMap_ofLoop _ hd hn p).symm)
  refine GenLoop.ext _ _ fun t => ext_value fun z => ?_
  have h : right (Nat.zero_add n) z = z := funext fun i => congrArg z (Fin.ext (by simp))
  refine congrArg₂ (· * ·) ?_ (congrArg (fun w : Fin n → ℝ => value (p t) w) h)
  exact (congrArg (fun w : Fin 0 → ℝ => value (n := 0) ((pointsEquiv A).symm a) w)
    (Subsingleton.elim _ 0)).trans ((pointsEquiv A).apply_symm_apply a)

variable (A)

/-- The coefficient of an element of `A[M]` at an element of `M`. -/
def coeffHom {M : Type} (m : M) : MonoidAlgebra A M →+ A :=
  (Finsupp.applyAddHom m).comp MonoidAlgebra.coeffAddEquiv.toAddMonoidHom

variable (M : Type) [CommMonoid M]

/-- The elements of `M` as points of the space `H(A[M])₀`. -/
def basisPoint : M →* strictPoints.obj (linearSphereRing (MonoidAlgebra A M)) :=
  (pointsEquiv _).symm.toMonoidHom.comp (MonoidAlgebra.of A M)

theorem monoidSum_eq (a : M →₀ HomotopyPiece (linearSphereRing A).obj k) :
    monoidSum (ringMap (algebraMap A (MonoidAlgebra A M))) (basisPoint A M) k a =
      a.sum fun m x => pieceMap k (MonoidAlgebra.singleAddHom m) x := by
  refine Finsupp.sum_congr fun m _ => (pointClass_smul (MonoidAlgebra.of A M m) _).trans
    ((pieceMap_comp _ _ _).trans (congrArg (pieceMap k · (a m)) (AddMonoidHom.ext fun c => ?_)))
  simp

/-- The Eilenberg-MacLane spectrum of `A[M]` is the monoid algebra of `M` over that of `A`. -/
theorem isMonoidAlgebra :
    IsMonoidAlgebra (ringMap (algebraMap A (MonoidAlgebra A M))) (basisPoint A M) := by
  classical
  refine fun k => ⟨fun a b hab => Finsupp.ext fun m => ?_, fun y => ?_⟩
  · have h (a : M →₀ HomotopyPiece (linearSphereRing A).obj k) : pieceMap k (coeffHom A m)
        (monoidSum (ringMap (algebraMap A (MonoidAlgebra A M))) (basisPoint A M) k a) = a m := by
      rw [monoidSum_eq, map_finsuppSum]
      refine (Finsupp.sum_congr fun m' _ => ?_).trans (Finsupp.sum_ite_self_eq' a m)
      refine (pieceMap_comp _ _ _).trans ?_
      split_ifs with hm
      · subst hm
        refine (congrArg (pieceMap k · _) (AddMonoidHom.ext fun c => ?_)).trans (pieceMap_id _)
        simp [coeffHom]
      · rw [show (coeffHom A m).comp (MonoidAlgebra.singleAddHom m') = 0 from
          AddMonoidHom.ext fun c => by simp [coeffHom, hm], pieceMap_zero]
        rfl
    rw [← h a, ← h b, hab]
  · obtain ⟨d, n, hd, hn, p, rfl⟩ := exists_ofLoop y
    obtain ⟨T, hT⟩ : ∃ T : Finset M, ∀ t (z : Fin n → ℝ) m,
        coeffHom A m (value (p t) z) ≠ 0 → m ∈ T :=
      have h := finite_coordinates (coeffHom A) (fun c => c.coeff.hasFiniteSupport) p.1.continuous
      ⟨h.toFinset, fun t z m hm => h.mem_toFinset.2 ⟨t, z, hm⟩⟩
    refine ⟨∑ m ∈ T, .single m (pieceMap k (coeffHom A m) (ofLoop hd hn p)), ?_⟩
    rw [monoidSum_eq, ← Finsupp.sum_finsetSum_index (fun _ => map_zero _) fun _ => map_add _]
    have h1 (m : M) : (Finsupp.single m (pieceMap k (coeffHom A m) (ofLoop hd hn p))).sum
        (fun m x => pieceMap k (MonoidAlgebra.singleAddHom m) x) =
          pieceMap k ((MonoidAlgebra.singleAddHom m).comp (coeffHom A m)) (ofLoop hd hn p) := by
      rw [Finsupp.sum_single_index]
      · exact pieceMap_comp _ _ _
      · exact map_zero _
    rw [Finset.sum_congr rfl fun m _ => h1 m, ← AddMonoidHom.finsetSum_apply, ← pieceMap_sum]
    refine (pieceMap_ofLoop _ hd hn p).trans (congrArg (ofLoop hd hn)
      (GenLoop.ext _ _ fun t => ext_value fun z => MonoidAlgebra.ext (Finsupp.ext fun m => ?_)))
    change ((∑ m ∈ T, (MonoidAlgebra.singleAddHom m).comp (coeffHom A m)) (value (p t) z)).coeff m =
      (value (p t) z).coeff m
    rw [AddMonoidHom.finsetSum_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine (Finset.sum_congr rfl fun m' _ => Finsupp.single_apply).trans
      ((Finset.sum_ite_eq' T m _).trans (ite_eq_left_iff.2 fun hm => ?_))
    exact (not_not.1 fun h => hm (hT t z m h)).symm

end ComplementaryLemmas.LinearSphereRing
