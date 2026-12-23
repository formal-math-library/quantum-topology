import Canon.Lemmas.ConformalNet.HaagDuality

/-!
# Haag duality on the circle

The standard form of `A(I)` is a vacuum sector of the circle made of `I` and its mirror image. For
`lo < m < hi` the double `D = [m, 2 hi - m]` of `[m, hi]` is an interval of that circle, and the
two copies of `[lo, m]` make up the complementary interval: every operator that commutes with both
of them comes from `A(D)`. One of the ends is moved back onto `hi` by inner covariance, which
leaves Haag duality inside `I`.

## Main results

* `ConformalNet.Net.IsConformal.exists_rep_double`: Haag duality for `D`.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace Net

variable {A : Net} {I : Interval} {m : ℝ}

/-- **Haag duality on the circle.**  On some standard form of `A(I)` the algebra of the double
`D = [m, 2 hi - m]` is represented by the left and right actions of `[m, hi]`, and it is the
commutant of the left and right actions of `[lo, m]`. -/
theorem IsConformal.exists_rep_double (hA : A.IsConformal) (h₁ : I.lo < m) (h₂ : m < I.hi) :
    ∃ (S : StandardForm (A.alg I).alg)
      (Φ : (A.alg (I.final h₂).doubleHi).Elements →⋆ₐ[ℂ] (S.space →L[ℂ] S.space)),
      IsNormalMap (fun z => Φ z) ∧
      (∀ y, Φ (A.map (Interval.Emb.incl (I := I.final h₂) (J := (I.final h₂).doubleHi)
          (le_refl m) (by simp only [Interval.doubleHi, Interval.final]; linarith)) y) =
        S.rep (A.map (Interval.Emb.incl (I := I.final h₂) (J := I) h₁.le (le_refl I.hi)) y)) ∧
      (∀ y, Φ (A.map (I.final h₂).reflectHi y) =
        (S.right (A.map (Interval.Emb.incl (I := I.final h₂) (J := I) h₁.le (le_refl I.hi))
          y)).unop) ∧
      ∀ T : S.space →L[ℂ] S.space,
        (∀ w, Commute T (S.rep (A.map (Interval.Emb.incl (I := I.initial h₁) (J := I)
            (le_refl I.lo) h₂.le) w)) ∧
          Commute T (S.right (A.map (Interval.Emb.incl (I := I.initial h₁) (J := I)
            (le_refl I.lo) h₂.le) w)).unop) →
        ∃ d, Φ d = T := by
  -- a larger double `D₀` around `hi`, containing both ends of `D`
  obtain ⟨m₀, hm₁, hm₂⟩ := exists_between h₁
  have hm : m₀ < I.hi := hm₂.trans h₂
  set D := (I.final h₂).doubleHi
  set D₀ := (I.final hm).doubleHi
  obtain ⟨S, Φ₀, hΦn, hΦσ, hΦτ⟩ := hA.vacuumSectorHi I hm hm₁
  set ι : Interval.Emb D D₀ := Interval.Emb.incl (I := D) (J := D₀) hm₂.le
    (show 2 * I.hi - m ≤ 2 * I.hi - m₀ by linarith)
  have hιp : ι.IsPreserving := Interval.Emb.isPreserving_incl _ _
  set inc : Interval.Emb (I.final h₂) (I.final hm) :=
    Interval.Emb.incl (I := I.final h₂) (J := I.final hm) hm₂.le (le_refl I.hi)
  refine ⟨S, Φ₀.comp (A.mapHom ι hιp), hΦn.comp (A.normalMapHom ι hιp), fun y => ?_, fun y => ?_,
    fun T hT => ?_⟩
  · show Φ₀ (A.map ι (A.map _ y)) = _
    rw [← A.map_comp, show ι.comp _ = (Interval.Emb.incl (I := I.final hm) (J := D₀) (le_refl m₀)
      (show I.hi ≤ 2 * I.hi - m₀ by linarith)).comp inc from Interval.Emb.ext rfl, A.map_comp,
      hΦσ, ← A.map_comp]
    rfl
  · show Φ₀ (A.map ι (A.map _ y)) = _
    rw [← A.map_comp, show ι.comp _ = (I.final hm).reflectHi.comp inc from Interval.Emb.ext rfl,
      A.map_comp, hΦτ, ← A.map_comp]
    rfl
  -- move `hi` to `2 hi - m`, keeping what lies left of `m`
  set K : Interval := ⟨m, 2 * I.hi - m₀, by linarith⟩
  set κ : Interval.Emb K D₀ := Interval.Emb.incl (I := K) (J := D₀) hm₂.le
    (le_refl (2 * I.hi - m₀))
  have hκp : κ.IsPreserving := Interval.Emb.isPreserving_incl _ _
  have hhi : I.hi ∈ Ioo K.lo K.hi := ⟨h₂, show I.hi < 2 * I.hi - m₀ by linarith⟩
  obtain ⟨φ, hφp, hφr, hφfix, hφc⟩ := Interval.Emb.exists_moving (I := K) (p := I.hi)
    (q := 2 * I.hi - m) hhi
    ⟨show m < 2 * I.hi - m by linarith, show 2 * I.hi - m < 2 * I.hi - m₀ by linarith⟩
  obtain ⟨u, hu, huA⟩ := hA.innerCovariance φ hφr hφfix
  set ψ := Φ₀.comp (A.mapHom κ hκp) with hψ
  set U := ψ u with hU
  have hU1 : star U * U = 1 := by
    rw [hU, ← StarHomClass.map_star, ← _root_.map_mul, hu.1, _root_.map_one]
  have hU2 : U * star U = 1 := by
    rw [hU, ← StarHomClass.map_star, ← _root_.map_mul, hu.2, _root_.map_one]
  have hUA : ∀ z, U * ψ z * star U = ψ (A.map φ z) := fun z => by
    rw [huA z, _root_.map_mul, _root_.map_mul, StarHomClass.map_star]
  have hφc' : (φ ⟨I.hi, Ioo_subset_Icc_self hhi⟩ : ℝ) = 2 * I.hi - m := hφc _ rfl
  set i₀ : Interval.Emb (I.initial h₁) I := Interval.Emb.incl (le_refl I.lo) h₂.le
  set i : Interval.Emb (I.final h₂) I := Interval.Emb.incl h₁.le (le_refl I.hi)
  set a₀ : Interval.Emb (I.initial hm₁) I := Interval.Emb.incl (le_refl I.lo) hm.le
  set j : Interval.Emb (I.final hm) I := Interval.Emb.incl hm₁.le (le_refl I.hi)
  set inc₀ : Interval.Emb (I.initial hm₁) (I.initial h₁) :=
    Interval.Emb.incl (I := I.initial hm₁) (J := I.initial h₁) (le_refl I.lo) hm₂.le
  set B : Interval := ⟨m₀, m, hm₂⟩
  set β : Interval.Emb B (I.final hm) :=
    Interval.Emb.incl (I := B) (J := I.final hm) (le_refl m₀) h₂.le
  set βI : Interval.Emb B (I.initial h₁) :=
    Interval.Emb.incl (I := B) (J := I.initial h₁) hm₁.le (le_refl m)
  have hright : ∀ a b, Commute (S.rep a) (S.right b).unop := fun a b =>
    S.toBimodule.left_right_comm a b
  -- `U` commutes with the left action of `[lo, m]`
  have hcovI₀ : a₀.range ∪ j.range = I.carrier := by
    rw [range_eq_Icc_of_forall_eq _ (fun _ => rfl), range_eq_Icc_of_forall_eq _ (fun _ => rfl)]
    exact Icc_union_Icc_eq_Icc hm₁.le hm.le
  have hUfix : ∀ w, Commute (S.rep (A.map i₀ w)) U := by
    have hL : inc₀.range ∪ βI.range = (I.initial h₁).carrier := by
      rw [range_eq_Icc_of_forall_eq _ (fun _ => rfl), range_eq_Icc_of_forall_eq _ (fun _ => rfl)]
      exact Icc_union_Icc_eq_Icc hm₁.le hm₂.le
    have hi₀p : i₀.IsPreserving := Interval.Emb.isPreserving_incl _ _
    have key := hA.commute_of_pieces inc₀ βI hL (S.rep.comp (A.mapHom i₀ hi₀p))
      (S.rep_normal.comp (A.normalMapHom i₀ hi₀p)) (T := {U, star U})
      (by rintro _ (rfl | rfl) <;> simp)
      (by
        intro z t ht
        show Commute t (S.rep (A.map i₀ (A.map inc₀ z)))
        rw [← A.map_comp]
        have h := (hA.commute_double_initial hm₁ hm S Φ₀ hΦn hΦσ hΦτ z
          (A.map κ u)).1.symm
        rcases ht with rfl | rfl
        · exact h
        · have h' := (hA.commute_double_initial hm₁ hm S Φ₀ hΦn hΦσ hΦτ (star z)
            (A.map κ u)).1.symm.star_star
          rwa [← StarHomClass.map_star S.rep, ← A.map_star, star_star] at h')
      (by
        intro z t ht
        have e : ∀ z, S.rep (A.map i₀ (A.map βI z)) =
            Φ₀ (A.map ((Interval.Emb.incl (I := I.final hm) (J := D₀) (le_refl m₀)
              (show I.hi ≤ 2 * I.hi - m₀ by linarith)).comp β) z) := fun z => by
          rw [A.map_comp _ β, hΦσ, ← A.map_comp, ← A.map_comp]
          rfl
        show Commute t (S.rep (A.map i₀ (A.map βI z)))
        have hloc : ∀ z, Commute (A.map κ u) (A.map ((Interval.Emb.incl (I := I.final hm) (J := D₀)
            (le_refl m₀) (show I.hi ≤ 2 * I.hi - m₀ by linarith)).comp β) z) := fun z => by
          refine hA.locality _ _ ?_ u z
          rw [range_eq_Icc_of_forall_eq _ (fun _ => rfl),
            range_eq_Icc_of_forall_eq _ (fun _ => rfl), interior_Icc, interior_Icc]
          exact Set.disjoint_left.2 fun _ h h' => lt_asymm h.1 h'.2
        rcases ht with rfl | rfl
        · rw [e]; exact (hloc z).map Φ₀
        · have h' := ((hloc (star z)).map Φ₀).star_star
          rw [← e, ← StarHomClass.map_star S.rep, ← A.map_star, ← A.map_star, star_star] at h'
          exact h')
    exact fun w => (key w _ (.inl rfl)).symm
  have hTs : ∀ w, Commute (star T) (S.rep (A.map i₀ w)) ∧
      Commute (star T) (S.right (A.map i₀ w)).unop := fun w => by
    constructor
    · have h := (hT (star w)).1.star_star
      rwa [← StarHomClass.map_star, ← A.map_star, star_star] at h
    · have h := (hT (star w)).2.star_star
      rwa [← MulOpposite.unop_star, ← StarHomClass.map_star, ← A.map_star, star_star] at h
  -- the conjugate of `T` commutes with the right action, so it comes from `A(I)`
  obtain ⟨x, hx⟩ : star U * T * U ∈ Set.range S.rep := by
    let M₀ : Set (S.space →L[ℂ] S.space) := {star U * T * U, star U * star T * U}
    have hM₀ : ∀ t ∈ M₀, star t ∈ M₀ := by
      rintro _ (rfl | rfl)
      · exact .inr (by simp only [star_mul, star_star, mul_assoc]; rfl)
      · exact .inl (by simp only [star_mul, star_star, mul_assoc])
    have hR := S.right_mem_of_generators (hA.le_generated a₀ j hcovI₀) (ofCommutant M₀) (by
      rintro _ (⟨w, rfl⟩ | ⟨w, rfl⟩)
      · refine ⟨A.map a₀ w, rfl, (mem_ofCommutant_of_star_mem hM₀).2 fun t ht => ?_⟩
        have hUw : Commute (S.right (A.map a₀ w)).unop U :=
          (hA.commute_double_initial hm₁ hm S Φ₀ hΦn hΦσ hΦτ w (A.map κ u)).2
        have e : A.map a₀ w = A.map i₀ (A.map inc₀ w) := by
          rw [← A.map_comp]
          rfl
        rcases ht with rfl | rfl <;> refine (commute_conj_of_commute hU1 ?_).eq <;>
          rw [conj_eq_of_commute hU2 hUw, e]
        · exact (hT _).2
        · exact (hTs _).2
      · refine ⟨A.map j w, rfl, (mem_ofCommutant_of_star_mem hM₀).2 fun t ht => ?_⟩
        -- the reflected piece, pushed beyond `2 hi - m`, is the right action of `[m₀, m]`
        set R : Interval.Emb (I.final hm) K := Interval.Emb.reflect (2 * I.hi)
          (show m ≤ 2 * I.hi - I.hi by linarith) (le_refl (2 * I.hi - m₀))
        set W : Interval := ⟨2 * I.hi - m, 2 * I.hi - m₀, by linarith⟩
        have hW : (φ.comp R).range ⊆ W.carrier := by
          rintro _ ⟨t, rfl⟩
          refine ⟨?_, (φ (R t)).2.2⟩
          show 2 * I.hi - m ≤ _
          rw [← hφc']
          refine Subtype.coe_le_coe.2 (hφp.monotone ?_)
          show I.hi ≤ 2 * I.hi - t
          linarith [t.2.2, show (I.final hm).hi = I.hi from rfl]
        set back : Interval.Emb W B := Interval.Emb.reflect (2 * I.hi)
          (show m₀ ≤ 2 * I.hi - (2 * I.hi - m₀) by linarith)
          (show 2 * I.hi - (2 * I.hi - m) ≤ m by linarith)
        set v := A.map back (A.map ((φ.comp R).corestrict W hW) w)
        have hv : U * (S.right (A.map j w)).unop * star U =
            (S.right (A.map i₀ (A.map βI v))).unop := by
          have e₁ : (S.right (A.map j w)).unop = ψ (A.map R w) := by
            rw [← hΦτ]
            show _ = Φ₀ (A.map κ (A.map R w))
            rw [← A.map_comp]
            exact congrArg Φ₀ (congrArg (fun f : Interval.Emb (I.final hm) D₀ => A.map f w)
              (Interval.Emb.ext rfl))
          rw [e₁, hUA, show A.map i₀ (A.map βI v) = A.map j (A.map β v) by
            rw [← A.map_comp i₀ βI, ← A.map_comp j β]; rfl, ← hΦτ]
          show Φ₀ (A.map κ (A.map φ (A.map R w))) = _
          simp only [v, ← A.map_comp]
          refine congrArg Φ₀ (congrArg (fun f : Interval.Emb (I.final hm) D₀ => A.map f w)
            (Interval.Emb.ext (funext fun t => Subtype.ext ?_)))
          exact (sub_sub_cancel (2 * I.hi) (φ (R t) : ℝ)).symm
        rcases ht with rfl | rfl <;> refine (commute_conj_of_commute hU1 ?_).eq <;> rw [hv]
        · exact (hT _).2
        · exact (hTs _).2)
    refine S.mem_range_rep _ (Set.mem_centralizer_iff.2 fun g hg => ?_)
    obtain ⟨z, rfl⟩ := (S.mem_commutant g).1 hg
    exact ((mem_ofCommutant_of_star_mem hM₀).1 (hR z) _ (.inl rfl)).symm
  -- and then from `A[m, hi]`
  have hxU : T = U * S.rep x * star U := by
    rw [hx]
    simp only [← mul_assoc, hU2, one_mul]
    rw [mul_assoc, hU2, mul_one]
  have hx₀ : ∀ w, Commute x (A.map i₀ w) := fun w => S.rep_injective <| by
    have h : Commute (star U * T * U) (S.rep (A.map i₀ w)) := commute_conj_of_commute hU1 <| by
      rw [conj_eq_of_commute hU2 (hUfix w)]
      exact (hT w).1
    rw [_root_.map_mul, _root_.map_mul, hx]
    exact h.eq
  obtain ⟨y, hy⟩ := (hA.mem_range_map_final_iff h₁ h₂ x).2 hx₀
  set σK : Interval.Emb (I.final h₂) K := Interval.Emb.incl (I := I.final h₂) (J := K)
    (le_refl m) (show I.hi ≤ 2 * I.hi - m₀ by linarith)
  have hD : (φ.comp σK).range ⊆ D.carrier := by
    rintro _ ⟨t, rfl⟩
    refine ⟨(φ (σK t)).2.1, ?_⟩
    show _ ≤ 2 * I.hi - m
    rw [← hφc']
    exact Subtype.coe_le_coe.2 (hφp.monotone t.2.2)
  refine ⟨A.map ((φ.comp σK).corestrict D hD) y, ?_⟩
  have e₂ : S.rep x = ψ (A.map σK y) := by
    rw [← hy]
    show _ = Φ₀ (A.map κ (A.map σK y))
    rw [← A.map_comp, show κ.comp σK = (Interval.Emb.incl (I := I.final hm) (J := D₀) (le_refl m₀)
      (show I.hi ≤ 2 * I.hi - m₀ by linarith)).comp inc from Interval.Emb.ext rfl, A.map_comp,
      hΦσ, ← A.map_comp]
    rfl
  rw [hxU, e₂, hUA]
  show Φ₀ (A.map ι (A.map _ y)) = Φ₀ (A.map κ (A.map φ (A.map σK y)))
  simp only [← A.map_comp]
  rfl

end Net

end ConformalNet
