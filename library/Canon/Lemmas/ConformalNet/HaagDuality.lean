import Canon.Lemmas.ConformalNet.ElementAlgebra
import Canon.Lemmas.ConformalNet.MoveCut
import Canon.Lemmas.VonNeumann.SpatialTensor.Normal

/-!
# Haag duality inside an interval

For a conformal net, an element of the algebra of an interval commutes with the algebra of a
subinterval reaching one end exactly when it comes from the complementary subinterval. The vacuum
sector axiom puts the interval and the double of a piece at its right end on one standard form;
inner covariance gives a unitary of the double that moves the end to the cut, and conjugation by
it carries the duality of the standard form to the cut.

## Main results

* `ConformalNet.Net.IsConformal.mem_range_map_initial_iff`: the relative commutant of a final
  subinterval is the initial one.
* `ConformalNet.Net.IsConformal.mem_range_map_final_iff`: the mirror image.
-/

open Filter Topology Set VonNeumannAlgebra
open scoped InnerProductSpace

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instElementsSemiring instElementsAlgebra

namespace Net

variable {A : Net} {I J K : Interval}

/-- The map of an orientation preserving embedding, as a homomorphism. -/
def mapHom (A : Net) (f : Interval.Emb I J) (hf : f.IsPreserving) :
    (A.alg I).Elements →⋆ₐ[ℂ] (A.alg J).Elements where
  toFun := A.map f
  map_one' := A.map_one f
  map_mul' := A.map_mul f hf
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, A.map_one]
  map_star' := A.map_star f

/-- The value of `mapHom`. -/
theorem mapHom_apply (A : Net) (f : Interval.Emb I J) (hf : f.IsPreserving)
    (x : (A.alg I).Elements) : A.mapHom f hf x = A.map f x :=
  rfl

/-- An inclusion has the interval as its image. -/
theorem range_eq_Icc_of_forall_eq (f : Interval.Emb I J) (h : ∀ t, (f t : ℝ) = t) :
    f.range = Set.Icc I.lo I.hi :=
  (congrArg Set.range (funext h)).trans Subtype.range_coe

/-- The normal homomorphism of an orientation preserving embedding. -/
def normalMapHom (A : Net) (f : Interval.Emb I J) (hf : f.IsPreserving) :
    NormalStarAlgHom (A.alg I).alg (A.alg J).alg :=
  ⟨A.mapHom f hf, A.map_normal f⟩

/-- The algebra of a covered interval is inside the double commutant of the two pieces. -/
theorem IsConformal.le_generated (hA : A.IsConformal) (f : Interval.Emb I K)
    (g : Interval.Emb J K) (hcov : f.range ∪ g.range = K.carrier) :
    (A.alg K).alg ≤ generated
      (Set.range (fun x => (A.map f x).1) ∪ Set.range fun y => (A.map g y).1) :=
  (hA.strongAdditivity f g hcov).2 (subset_generated _)

/-- A representation of a covered interval that commutes on the two pieces with a set of
operators closed under adjoints commutes with it everywhere. -/
theorem IsConformal.commute_of_pieces (hA : A.IsConformal) (f : Interval.Emb I K)
    (g : Interval.Emb J K) (hcov : f.range ∪ g.range = K.carrier) {G : Type}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (π : (A.alg K).Elements →⋆ₐ[ℂ] (G →L[ℂ] G)) (hπ : IsNormalMap fun x => π x)
    {T : Set (G →L[ℂ] G)} (hT : ∀ t ∈ T, star t ∈ T)
    (hf : ∀ x, ∀ t ∈ T, Commute t (π (A.map f x)))
    (hg : ∀ y, ∀ t ∈ T, Commute t (π (A.map g y))) (z : (A.alg K).Elements) :
    ∀ t ∈ T, Commute t (π z) := by
  have h := IsNormalMap.apply_mem_of_generators (hA.le_generated f g hcov) π hπ (ofCommutant T)
    (by
      rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
      · exact ⟨A.map f x, rfl, (mem_ofCommutant_of_star_mem hT).2 fun t ht => (hf x t ht).eq⟩
      · exact ⟨A.map g y, rfl, (mem_ofCommutant_of_star_mem hT).2 fun t ht => (hg y t ht).eq⟩) z
  exact fun t ht => (mem_ofCommutant_of_star_mem hT).1 h t ht

attribute [local instance 10000] Algebra.toModule in
/-- A von Neumann algebra that holds the right action of generators holds all of it. -/
theorem _root_.VonNeumannAlgebra.StandardForm.right_mem_of_generators {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {G : Set (H →L[ℂ] H)} (hG : M ≤ generated G) (S : StandardForm M)
    (R : VonNeumannAlgebra S.space)
    (h : ∀ g ∈ G, ∃ y : M.toStarSubalgebra, (y : H →L[ℂ] H) = g ∧ (S.right y).unop ∈ R)
    (y : M.toStarSubalgebra) : (S.right y).unop ∈ R := by
  classical
  let r : M.toStarSubalgebra →ₗ[ℂ] (S.space →L[ℂ] S.space) :=
    (MulOpposite.opLinearEquiv ℂ).symm.toLinearMap ∘ₗ S.right.toAlgHom.toLinearMap
  let E : StarSubalgebra ℂ M.toStarSubalgebra :=
    { carrier := {w | (S.right w).unop ∈ R}
      mul_mem' := fun {a b} ha hb => by
        show (S.right (a * b)).unop ∈ R
        rw [_root_.map_mul, MulOpposite.unop_mul]
        exact mul_mem hb ha
      one_mem' := by
        show (S.right 1).unop ∈ R
        rw [_root_.map_one]
        exact one_mem _
      add_mem' := fun {a b} ha hb => by
        show (S.right (a + b)).unop ∈ R
        rw [show S.right (a + b) = _ from S.right.map_add' a b]
        exact add_mem ha hb
      zero_mem' := by
        show (S.right 0).unop ∈ R
        rw [_root_.map_zero]
        exact zero_mem _
      algebraMap_mem' := fun c => by
        show (S.right (algebraMap ℂ _ c)).unop ∈ R
        rw [AlgHomClass.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
          Algebra.algebraMap_eq_smul_one]
        exact VonNeumannAlgebra.smul_one_mem _ c
      star_mem' := fun {a} ha => by
        show (S.right (star a)).unop ∈ R
        rw [StarHomClass.map_star, MulOpposite.unop_star]
        exact star_mem ha }
  refine mem_of_generators hG E (R.isClosed_toStarSubalgebra.preimage
    (AddMonoidHomClass.continuous_of_bound r 1 fun w =>
      show ‖(S.right w).unop‖ ≤ _ by simpa using S.right_normal.1 w) :)
    (fun g hg => (h g hg).imp fun w hw => ⟨hw.2, hw.1⟩) (fun d w hd hball hlim => ?_) y
  show (S.right w).unop ∈ R
  rw [← commutant_commutant R, mem_commutant_iff]
  intro z hz
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun v' => ?_
  simp only [mul_apply_eq_comp]
  rw [← ContinuousLinearMap.adjoint_inner_left z]
  refine tendsto_nhds_unique
    ((IsNormalMap.tendsto r S.right_normal (.of_forall hball) hlim v _).congr fun a => ?_)
    (IsNormalMap.tendsto r S.right_normal (.of_forall hball) hlim (z v) v')
  have e := congrArg (fun T : S.space →L[ℂ] S.space => ⟪v', T v⟫_ℂ)
    (mem_commutant_iff.1 hz _ (hd a))
  simp only [mul_apply_eq_comp] at e
  rw [ContinuousLinearMap.adjoint_inner_left]
  exact e.symm

section Conjugation

variable {R : Type*} [Monoid R] [StarMul R] {U T V : R}

/-- Conjugation by a unitary moves a commutation to the other side. -/
theorem commute_conj_of_commute (hU : star U * U = 1) (h : Commute T (U * V * star U)) :
    Commute (star U * T * U) V :=
  calc star U * T * U * V = star U * T * (U * V * star U) * U := by
        simp only [mul_assoc, hU, mul_one]
    _ = star U * (U * V * star U * T) * U := by rw [mul_assoc (star U) T, h.eq]
    _ = _ := by simp only [← mul_assoc, hU, one_mul]

/-- An element that commutes with a unitary is fixed by conjugation. -/
theorem conj_eq_of_commute (hU : U * star U = 1) (h : Commute T U) : U * T * star U = T := by
  rw [← h.eq, mul_assoc, hU, mul_one]

end Conjugation

section Duality

variable (hA : A.IsConformal) {c : ℝ} (h₁ : I.lo < c) (h₂ : c < I.hi)

include hA in
/-- The algebras of the two pieces commute. -/
theorem IsConformal.commute_initial_final (x : (A.alg (I.initial h₁)).Elements)
    (y : (A.alg (I.final h₂)).Elements) : Commute
      (A.map (Interval.Emb.incl (I := I.initial h₁) (J := I) (le_refl I.lo) h₂.le) x)
      (A.map (Interval.Emb.incl (I := I.final h₂) (J := I) h₁.le (le_refl I.hi)) y) := by
  refine hA.locality _ _ ?_ x y
  rw [range_eq_Icc_of_forall_eq _ (fun _ => rfl), range_eq_Icc_of_forall_eq _ (fun _ => rfl),
    interior_Icc, interior_Icc]
  exact Set.disjoint_left.2 fun _ h h' => lt_asymm h.2 h'.1

section Double

variable {m : ℝ} (hm₁ : I.lo < m) (hm : m < I.hi) (S : StandardForm (A.alg I).alg)
  (Φ : (A.alg (I.final hm).doubleHi).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space))
  (hΦn : IsNormalMap fun z => Φ z)
  (hΦσ : ∀ y, Φ (A.map (Interval.Emb.incl (I := I.final hm) (J := (I.final hm).doubleHi)
      (le_refl m) (by simp only [Interval.doubleHi, Interval.final]; linarith)) y) =
    S.rep (A.map (Interval.Emb.incl (I := I.final hm) (J := I) hm₁.le (le_refl I.hi)) y))
  (hΦτ : ∀ y, Φ (A.map (I.final hm).reflectHi y) =
    (S.right (A.map (Interval.Emb.incl (I := I.final hm) (J := I) hm₁.le (le_refl I.hi)) y)).unop)

include hA hΦn hΦσ hΦτ

/-- The double at the right end commutes with both actions of the piece left of it. -/
theorem IsConformal.commute_double_initial (w : (A.alg (I.initial hm₁)).Elements)
    (u : (A.alg (I.final hm).doubleHi).Elements) :
    Commute (S.rep (A.map (Interval.Emb.incl (I := I.initial hm₁) (J := I)
        (le_refl I.lo) hm.le) w)) (Φ u) ∧
      Commute (S.right (A.map (Interval.Emb.incl (I := I.initial hm₁) (J := I)
        (le_refl I.lo) hm.le) w)).unop (Φ u) := by
  set i₀ : Interval.Emb (I.initial hm₁) I := Interval.Emb.incl (le_refl I.lo) hm.le
  set σ : Interval.Emb (I.final hm) (I.final hm).doubleHi := Interval.Emb.incl (le_refl m)
    (by simp only [Interval.doubleHi, Interval.final]; linarith) with hσ
  set τ : Interval.Emb (I.final hm) (I.final hm).doubleHi := (I.final hm).reflectHi with hτ
  set j : Interval.Emb (I.final hm) I := Interval.Emb.incl hm₁.le (le_refl I.hi)
  have hcovD : σ.range ∪ τ.range = (I.final hm).doubleHi.carrier := by
    ext t
    simp only [hσ, hτ, Interval.Emb.range, Set.mem_union, Set.mem_range, Interval.Emb.incl,
      Interval.reflectHi, Subtype.exists, Interval.carrier, Interval.final, mem_Icc,
      Interval.doubleHi]
    constructor
    · rintro (⟨a, ⟨h, h'⟩, rfl⟩ | ⟨a, ⟨h, h'⟩, rfl⟩) <;> exact ⟨by linarith, by linarith⟩
    · rintro ⟨h, h'⟩
      rcases le_total t I.hi with ht | ht
      · exact .inl ⟨t, ⟨h, ht⟩, rfl⟩
      · exact .inr ⟨2 * I.hi - t, ⟨by linarith, by linarith⟩, by ring⟩
  have hright : ∀ a b, Commute (S.rep a) (S.right b).unop := fun a b =>
    S.toBimodule.left_right_comm a b
  have hloc : ∀ w y, Commute (A.map i₀ w) (A.map j y) := fun w y =>
    hA.commute_initial_final hm₁ hm w y
  have key := hA.commute_of_pieces σ τ hcovD Φ hΦn
    (T := Set.range (fun w => S.rep (A.map i₀ w)) ∪
      Set.range fun w => (S.right (A.map i₀ w)).unop)
    (by
      rintro _ (⟨w, rfl⟩ | ⟨w, rfl⟩)
      · exact .inl ⟨star w, by simp only [A.map_star, StarHomClass.map_star]⟩
      · exact .inr ⟨star w, by
          simp only [A.map_star, StarHomClass.map_star, MulOpposite.unop_star]⟩)
    (by
      rintro z _ (⟨w, rfl⟩ | ⟨w, rfl⟩)
      · rw [hΦσ]
        exact (hloc w z).map S.rep
      · rw [hΦσ]
        exact (hright _ _).symm)
    (by
      rintro z _ (⟨w, rfl⟩ | ⟨w, rfl⟩)
      · rw [hΦτ]
        exact hright _ _
      · rw [hΦτ]
        exact ((hloc w z).map S.right).unop) u
  exact ⟨key _ (.inl ⟨w, rfl⟩), key _ (.inr ⟨w, rfl⟩)⟩

/-- An element that commutes with the algebra of `[c, hi]` commutes on the standard form with the
part `[c, 2 hi - m]` of the double. -/
theorem IsConformal.commute_double_final (hmc : m < c) (x : (A.alg I).Elements)
    (hx : ∀ y, Commute x (A.map
        (Interval.Emb.incl (I := I.final h₂) (J := I) h₁.le (le_refl I.hi)) y))
    (w : (A.alg ⟨c, 2 * I.hi - m, by linarith⟩).Elements) :
    Commute (S.rep x) (Φ (A.map (Interval.Emb.incl (I := ⟨c, 2 * I.hi - m, by linarith⟩)
      (J := (I.final hm).doubleHi) hmc.le (le_refl (2 * I.hi - m))) w)) := by
  have hxs : ∀ y, Commute (star x) (A.map
      (Interval.Emb.incl (I := I.final h₂) (J := I) h₁.le (le_refl I.hi)) y) := fun y => by
    have h := (hx (star y)).star_star
    rwa [← A.map_star, star_star] at h
  set D₂ : Interval := ⟨c, 2 * I.hi - m, by linarith⟩ with hD₂
  set ι₂ : Interval.Emb D₂ (I.final hm).doubleHi :=
    Interval.Emb.incl hmc.le (le_refl (2 * I.hi - m))
  set σ₂ : Interval.Emb (I.final h₂) D₂ := Interval.Emb.incl (I := I.final h₂) (J := D₂)
    (le_refl c) (by simp only [hD₂, Interval.final]; linarith) with hσ₂
  set τ₂ : Interval.Emb (I.final hm) D₂ := Interval.Emb.reflect (2 * I.hi)
    (by simp only [hD₂, Interval.final]; linarith) (by simp only [hD₂, Interval.final]; linarith)
    with hτ₂
  set incJ : Interval.Emb (I.final h₂) (I.final hm) :=
    Interval.Emb.incl (I := I.final h₂) (J := I.final hm) hmc.le (le_refl I.hi)
  have hcov₂ : σ₂.range ∪ τ₂.range = D₂.carrier := by
    ext t
    simp only [hσ₂, hτ₂, Interval.Emb.range, Set.mem_union, Set.mem_range, Interval.Emb.incl,
      Interval.Emb.reflect, Interval.Emb.ofFun, Subtype.exists, Interval.carrier, Interval.final,
      mem_Icc, hD₂]
    constructor
    · rintro (⟨a, ⟨h, h'⟩, rfl⟩ | ⟨a, ⟨h, h'⟩, rfl⟩) <;> exact ⟨by linarith, by linarith⟩
    · rintro ⟨h, h'⟩
      rcases le_total t I.hi with ht | ht
      · exact .inl ⟨t, ⟨h, ht⟩, rfl⟩
      · exact .inr ⟨2 * I.hi - t, ⟨by linarith, by linarith⟩, by ring⟩
  have hright : ∀ a b, Commute (S.rep a) (S.right b).unop := fun a b =>
    S.toBimodule.left_right_comm a b
  have hι₂p : ι₂.IsPreserving := Interval.Emb.isPreserving_incl _ _
  have key := hA.commute_of_pieces σ₂ τ₂ hcov₂ (Φ.comp (A.mapHom ι₂ hι₂p))
    (hΦn.comp (A.normalMapHom ι₂ hι₂p))
    (T := {S.rep x, S.rep (star x)})
    (by
      rintro _ (rfl | rfl)
      · exact .inr (StarHomClass.map_star _ _).symm
      · exact .inl (by rw [← StarHomClass.map_star, star_star]))
    (by
      intro z t ht
      have e : Φ (A.map ι₂ (A.map σ₂ z)) = S.rep (A.map
          (Interval.Emb.incl (I := I.final h₂) (J := I) h₁.le (le_refl I.hi)) z) := by
        rw [← A.map_comp, show ι₂.comp σ₂ = (Interval.Emb.incl (I := I.final hm)
            (J := (I.final hm).doubleHi) (le_refl m)
            (by simp only [Interval.doubleHi, Interval.final]; linarith)).comp incJ
            from Interval.Emb.ext rfl,
          A.map_comp, hΦσ, ← A.map_comp]
        rfl
      show Commute t (Φ (A.map ι₂ (A.map σ₂ z)))
      rw [e]
      rcases ht with rfl | rfl
      · exact (hx z).map S.rep
      · exact (hxs z).map S.rep)
    (by
      intro z t ht
      have e : Φ (A.map ι₂ (A.map τ₂ z)) =
          (S.right (A.map (Interval.Emb.incl (I := I.final hm) (J := I) hm₁.le (le_refl I.hi))
            z)).unop := by
        rw [← A.map_comp, show ι₂.comp τ₂ = (I.final hm).reflectHi from Interval.Emb.ext rfl]
        exact hΦτ z
      show Commute t (Φ (A.map ι₂ (A.map τ₂ z)))
      rw [e]
      rcases ht with rfl | rfl <;> exact hright _ _)
  exact key _ _ (.inl rfl)

end Double

include hA in
/-- **Haag duality inside an interval.**  The relative commutant of the algebra of `[c, hi]` in
that of `[lo, hi]` is the algebra of `[lo, c]`. -/
theorem IsConformal.mem_range_map_initial_iff (x : (A.alg I).Elements) :
    x ∈ Set.range (A.map (Interval.Emb.incl (I := I.initial h₁) (J := I) (le_refl I.lo) h₂.le)) ↔
      ∀ y, Commute x (A.map
        (Interval.Emb.incl (I := I.final h₂) (J := I) h₁.le (le_refl I.hi)) y) := by
  refine ⟨fun ⟨w, hw⟩ y => hw ▸ hA.commute_initial_final h₁ h₂ w y, fun hx => ?_⟩
  have hxs : ∀ y, Commute (star x) (A.map
      (Interval.Emb.incl (I := I.final h₂) (J := I) h₁.le (le_refl I.hi)) y) := fun y => by
    have h := (hx (star y)).star_star
    rwa [← A.map_star, star_star] at h
  -- the cut `m`, the piece `J = [m, hi]`, its double, and the unitary moving `hi` to `c`
  obtain ⟨m, hm₁, hm₂⟩ := exists_between h₁
  have hm : m < I.hi := hm₂.trans h₂
  obtain ⟨S, Φ, hΦn, hΦσ, hΦτ⟩ := hA.vacuumSectorHi I hm hm₁
  set σ : Interval.Emb (I.final hm) (I.final hm).doubleHi := Interval.Emb.incl (le_refl m)
    (by simp only [Interval.doubleHi, Interval.final]; linarith) with hσ
  set τ : Interval.Emb (I.final hm) (I.final hm).doubleHi := (I.final hm).reflectHi with hτ
  set j : Interval.Emb (I.final hm) I := Interval.Emb.incl hm₁.le (le_refl I.hi) with hj
  set i₀ : Interval.Emb (I.initial hm₁) I := Interval.Emb.incl (le_refl I.lo) hm.le with hi₀
  have hhi : I.hi ∈ Ioo (I.final hm).doubleHi.lo (I.final hm).doubleHi.hi :=
    ⟨hm, show I.hi < 2 * I.hi - m by linarith⟩
  obtain ⟨φ, hφp, hφr, hφfix, hφc⟩ := Interval.Emb.exists_moving
    (I := (I.final hm).doubleHi) (p := I.hi) (q := c) hhi
    ⟨hm₂, show c < 2 * I.hi - m by linarith⟩
  obtain ⟨u, hu, huA⟩ := hA.innerCovariance φ hφr hφfix
  set U := Φ u with hU
  have hU1 : star U * U = 1 := by
    rw [hU, ← StarHomClass.map_star, ← _root_.map_mul, hu.1, _root_.map_one]
  have hU2 : U * star U = 1 := by
    rw [hU, ← StarHomClass.map_star, ← _root_.map_mul, hu.2, _root_.map_one]
  have hUA : ∀ z, U * Φ z * star U = Φ (A.map φ z) := fun z => by
    rw [huA z, _root_.map_mul, _root_.map_mul, StarHomClass.map_star]
  have hφc' : (φ ⟨I.hi, Ioo_subset_Icc_self hhi⟩ : ℝ) = c := hφc _ rfl
  have hUfix := fun w => hA.commute_double_initial hm₁ hm S Φ hΦn hΦσ hΦτ w u
  have hcovI : i₀.range ∪ j.range = I.carrier := by
    rw [hi₀, hj, range_eq_Icc_of_forall_eq _ (fun _ => rfl),
      range_eq_Icc_of_forall_eq _ (fun _ => rfl)]
    exact Icc_union_Icc_eq_Icc hm₁.le hm.le
  have hright : ∀ a b, Commute (S.rep a) (S.right b).unop := fun a b =>
    S.toBimodule.left_right_comm a b
  set D₂ : Interval := ⟨c, 2 * I.hi - m, by linarith⟩
  -- the conjugate of `x` commutes with the right action, so it comes from `A(I)`
  obtain ⟨x', hx'⟩ : star U * S.rep x * U ∈ Set.range S.rep := by
    let T : Set (S.space →L[ℂ] S.space) := {star U * S.rep x * U, star U * S.rep (star x) * U}
    have hT : ∀ t ∈ T, star t ∈ T := by
      rintro _ (rfl | rfl)
      · refine .inr ?_
        simp only [star_mul, star_star, ← StarHomClass.map_star, mul_assoc]
        rfl
      · refine .inl ?_
        simp only [star_mul, star_star, ← StarHomClass.map_star, mul_assoc]
    have hR := S.right_mem_of_generators (hA.le_generated i₀ j hcovI) (ofCommutant T) (by
      rintro _ (⟨w, rfl⟩ | ⟨w, rfl⟩)
      · refine ⟨A.map i₀ w, rfl, (mem_ofCommutant_of_star_mem hT).2 fun t ht => ?_⟩
        rcases ht with rfl | rfl <;> refine (commute_conj_of_commute hU1 ?_).eq <;>
          rw [conj_eq_of_commute hU2 (hUfix w).2] <;> exact hright _ _
      · refine ⟨A.map j w, rfl, (mem_ofCommutant_of_star_mem hT).2 fun t ht => ?_⟩
        have hL : (φ.comp τ).range ⊆ D₂.carrier := by
          rintro _ ⟨t, rfl⟩
          refine ⟨?_, (φ (τ t)).2.2⟩
          show c ≤ _
          rw [← hφc']
          refine Subtype.coe_le_coe.2 (hφp.monotone ?_)
          show I.hi ≤ 2 * I.hi - t
          linarith [t.2.2, show (I.final hm).hi = I.hi from rfl]
        have hv : U * (S.right (A.map j w)).unop * star U = Φ (A.map (Interval.Emb.incl (I := D₂)
            (J := (I.final hm).doubleHi) hm₂.le (le_refl (2 * I.hi - m)))
              (A.map ((φ.comp τ).corestrict D₂ hL) w)) := by
          rw [← hΦτ, hUA, ← A.map_comp, ← A.map_comp]
          rfl
        rcases ht with rfl | rfl <;> refine (commute_conj_of_commute hU1 ?_).eq <;> rw [hv]
        · exact hA.commute_double_final h₁ h₂ hm₁ hm S Φ hΦn hΦσ hΦτ hm₂ x hx _
        · exact hA.commute_double_final h₁ h₂ hm₁ hm S Φ hΦn hΦσ hΦτ hm₂ (star x) hxs _)
    refine S.mem_range_rep _ (Set.mem_centralizer_iff.2 fun g hg => ?_)
    obtain ⟨z, rfl⟩ := (S.mem_commutant g).1 hg
    exact ((mem_ofCommutant_of_star_mem hT).1 (hR z) _ (.inl rfl)).symm
  -- which the unitary carries left of the cut
  have hxU : S.rep x = U * S.rep x' * star U := by
    rw [hx']
    simp only [← mul_assoc, hU2, one_mul]
    rw [mul_assoc, hU2, mul_one]
  have hinlp :
      (Interval.Emb.incl (I := I.initial h₁) (J := I) (le_refl I.lo) h₂.le).IsPreserving :=
    Interval.Emb.isPreserving_incl _ _
  let Q := IsNormalMap.range (S.rep.comp (A.mapHom
      (Interval.Emb.incl (I := I.initial h₁) (J := I) (le_refl I.lo) h₂.le) hinlp))
    (S.rep_normal.comp (A.normalMapHom
        (Interval.Emb.incl (I := I.initial h₁) (J := I) (le_refl I.lo) h₂.le) hinlp))
  have hQ : U * S.rep x' * star U ∈ Q := by
    let T : Set (S.space →L[ℂ] S.space) := (fun g => star U * g * U) '' (Q.commutant : Set _)
    have hT : ∀ t ∈ T, star t ∈ T := by
      rintro _ ⟨g, hg, rfl⟩
      exact ⟨star g, star_mem hg, by simp only [star_mul, star_star, mul_assoc]⟩
    have hmem : ∀ V, U * V * star U ∈ Q → V ∈ ofCommutant T := fun V hV =>
      (mem_ofCommutant_of_star_mem hT).2 <| by
        rintro _ ⟨g, hg, rfl⟩
        exact (commute_conj_of_commute hU1 ((mem_commutant_iff.1 hg _ hV).symm)).eq
    have h := IsNormalMap.apply_mem_of_generators (hA.le_generated i₀ j hcovI) S.rep S.rep_normal
      (ofCommutant T) (by
        rintro _ (⟨w, rfl⟩ | ⟨w, rfl⟩)
        · refine ⟨A.map i₀ w, rfl, hmem _ ?_⟩
          rw [conj_eq_of_commute hU2 (hUfix w).1]
          refine IsNormalMap.mem_range.2 ⟨A.map
            (Interval.Emb.incl (I := I.initial hm₁) (J := I.initial h₁) (le_refl I.lo) hm₂.le) w,
            ?_⟩
          show S.rep (A.map _ (A.map _ w)) = _
          rw [← A.map_comp]
          rfl
        · refine ⟨A.map j w, rfl, hmem _ ?_⟩
          set L : Interval := ⟨m, c, hm₂⟩
          have hL : (φ.comp σ).range ⊆ L.carrier := by
            rintro _ ⟨t, rfl⟩
            refine ⟨(φ (σ t)).2.1, ?_⟩
            show _ ≤ c
            rw [← hφc']
            exact Subtype.coe_le_coe.2 (hφp.monotone t.2.2)
          refine IsNormalMap.mem_range.2 ⟨A.map (Interval.Emb.incl (I := L) (J := I.initial h₁)
            hm₁.le (le_refl c)) (A.map ((φ.comp σ).corestrict L hL) w), ?_⟩
          show S.rep (A.map _ (A.map _ (A.map _ w))) = _
          rw [← hΦσ, hUA, ← A.map_comp φ σ, ← A.map_comp]
          have e : φ.comp σ = σ.comp ((Interval.Emb.incl (I := L) (J := I.final hm)
              (le_refl m) h₂.le).comp ((φ.comp σ).corestrict L hL)) := Interval.Emb.ext rfl
          conv_rhs => rw [e, A.map_comp, hΦσ, ← A.map_comp]
          rw [← A.map_comp]
          rfl) x'
    rw [← commutant_commutant Q, mem_commutant_iff]
    intro g hg
    have e : star U * g * U * S.rep x' = S.rep x' * (star U * g * U) :=
      (mem_ofCommutant_of_star_mem hT).1 h _ ⟨g, hg, rfl⟩
    calc g * (U * S.rep x' * star U)
        = U * (star U * g * U * S.rep x') * star U := by
          simp only [← mul_assoc, hU2, one_mul]
      _ = _ := by
          rw [e]
          simp only [mul_assoc, hU2, mul_one]
  obtain ⟨w, hw⟩ := IsNormalMap.mem_range.1 (hxU ▸ hQ : S.rep x ∈ Q)
  exact ⟨w, S.rep_injective hw⟩

include hA in
/-- **Haag duality inside an interval, mirrored.**  The relative commutant of the algebra of
`[lo, c]` in that of `[lo, hi]` is the algebra of `[c, hi]`. -/
theorem IsConformal.mem_range_map_final_iff (x : (A.alg I).Elements) :
    x ∈ Set.range (A.map (Interval.Emb.incl (I := I.final h₂) (J := I) h₁.le (le_refl I.hi))) ↔
      ∀ y, Commute x (A.map
        (Interval.Emb.incl (I := I.initial h₁) (J := I) (le_refl I.lo) h₂.le) y) := by
  refine ⟨fun ⟨w, hw⟩ y => hw ▸ (hA.commute_initial_final h₁ h₂ y w).symm, fun hx => ?_⟩
  -- reflect in the middle of `I`
  set c' := I.lo + I.hi - c with hc'
  have h₁' : I.lo < c' := by linarith
  have h₂' : c' < I.hi := by linarith
  set r : Interval.Emb I I := Interval.Emb.reflect (I.lo + I.hi) (by linarith) (by linarith)
  set r₁ : Interval.Emb (I.final h₂') (I.initial h₁) := Interval.Emb.reflect (I.lo + I.hi)
    (by simp only [Interval.initial, Interval.final]; linarith)
    (by simp only [Interval.initial, Interval.final]; linarith)
  set r₂ : Interval.Emb (I.initial h₁') (I.final h₂) := Interval.Emb.reflect (I.lo + I.hi)
    (by simp only [Interval.initial, Interval.final]; linarith)
    (by simp only [Interval.initial, Interval.final]; linarith)
  have hrr : ∀ z, A.map r (A.map r z) = z := fun z => by
    rw [← A.map_comp, show r.comp r = Interval.Emb.id I from
      Interval.Emb.ext (funext fun t => Subtype.ext (sub_sub_cancel (I.lo + I.hi) (t : ℝ))),
      A.map_id]
  have hcomm : ∀ z, Commute (A.map r x) (A.map
      (Interval.Emb.incl (I := I.final h₂') (J := I) h₁'.le (le_refl I.hi)) z) := fun z => by
    have h : A.map r (A.map
        (Interval.Emb.incl (I := I.initial h₁) (J := I) (le_refl I.lo) h₂.le) (A.map r₁ z)) = A.map
        (Interval.Emb.incl (I := I.final h₂') (J := I) h₁'.le (le_refl I.hi)) z := by
      rw [← A.map_comp, ← A.map_comp]
      exact congrArg (fun f : Interval.Emb (I.final h₂') I => A.map f z) (Interval.Emb.ext
        (funext fun t => Subtype.ext (sub_sub_cancel (I.lo + I.hi) (t : ℝ))))
    have hnp : ¬ r.IsPreserving := Interval.Emb.not_isPreserving_reflect _ _ _
    rw [← h, commute_iff_eq, ← A.map_mul_rev r hnp, ← A.map_mul_rev r hnp,
      (hx (A.map r₁ z)).eq]
  obtain ⟨v, hv⟩ := (hA.mem_range_map_initial_iff h₁' h₂' (A.map r x)).2 hcomm
  refine ⟨A.map r₂ v, ?_⟩
  rw [← hrr x, ← hv, ← A.map_comp, ← A.map_comp]
  exact congrArg (fun f : Interval.Emb (I.initial h₁') I => A.map f v) (Interval.Emb.ext rfl)

end Duality

end Net

end ConformalNet
