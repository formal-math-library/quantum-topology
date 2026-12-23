/-
Tests of the monoid of framed points.
-/
import Canon.FurtherTheorems.NormalTangle.Duals.Sanity
import Canon.FurtherTheorems.NormalTangle.Monoid
import Canon.FurtherTheorems.NormalTangle.Sanity

/-!
# Examples of products of framed points

* The positive and the negative point have different isotopy classes.
* They do not cancel: a product is empty only if both factors are.
* On the line they do not commute: the first factor of a product is on the left.
* The isotopy classes of framed points on the line are the strings of positive and negative points,
  and in higher dimensions the pairs of their numbers.
-/

namespace FurtherTheorems.FramedPoints

/-- The positive and the negative point have different isotopy classes. -/
theorem isotopyClass_point_ne_star (k : ℕ) :
    (point k).isotopyClass ≠ star (point k).isotopyClass := fun h =>
  not_isIsotopic_mirror k (isotopyClass_eq_iff.1 h)

/-- No points cancel: two framed `0`-tangles side by side have no points only if neither has. -/
theorem isotopyClass_mul_eq_one_iff {k : ℕ} {a b : IsotopyClass k} :
    a * b = 1 ↔ a = 1 ∧ b = 1 := by
  have h0 : IsEmpty (empty k).carrier := ⟨fun x => x.2.choose.elim⟩
  have h1 (S : FramedPoints k) (hS : IsEmpty S.carrier) : S.isotopyClass = 1 :=
    Quotient.sound ⟨{
      equiv := .equivOfIsEmpty _ _
      path := isEmptyElim
      framePath := isEmptyElim
      injective_path := fun _ => Function.injective_of_subsingleton _
      path_mem_Ioo := isEmptyElim
      linearIndependent_framePath := isEmptyElim }⟩
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2, one_mul]⟩
  obtain ⟨S⟩ := a
  obtain ⟨T⟩ := b
  obtain ⟨H⟩ := isotopyClass_eq_iff.1 h
  exact ⟨h1 S ⟨fun x => h0.false (H.equiv ⟨_, .inl x, rfl⟩)⟩,
    h1 T ⟨fun x => h0.false (H.equiv ⟨_, .inr x, rfl⟩)⟩⟩

/-- On the line the positive and the negative point do not commute. -/
theorem not_commute_isotopyClass_point :
    ¬ Commute (point 0).isotopyClass (star (point 0).isotopyClass) := fun h =>
  not_isIsotopic_beside (isotopyClass_eq_iff.1 h)

/-- The product of the positive and the negative point of the line is a positive point on the left
of a negative one: the vector at the first points to the right, and that at the second to the
left. -/
theorem exists_lt_of_isotopyClass_eq {S : FramedPoints 0}
    (h : S.isotopyClass = (point 0).isotopyClass * star (point 0).isotopyClass) :
    ∃ x y : S.carrier, x.1 0 < y.1 0 ∧ 0 < S.framing.frame x 0 0 ∧ S.framing.frame y 0 0 < 0 := by
  obtain ⟨T, ⟨p, f, ⟨e, he, hf'⟩, hp, hf⟩, hT⟩ := exists_hasSigns_prod (k := 0) ![true, false]
  obtain ⟨H⟩ := isotopyClass_eq_iff.1 (h.trans (hT.trans (by simp [signedPoint])).symm).symm
  have h0 := frameDet_mul_pos_of_isotopy H (e 0)
  have h1 := frameDet_mul_pos_of_isotopy H (e 1)
  rw [hf'] at h0 h1
  have hdet (v : Fin 1 → EuclideanSpace ℝ (Fin 1)) : frameDet v = v 0 0 :=
    (frameDet_eq_det v).trans (Matrix.det_fin_one _)
  refine ⟨H.equiv (e 0), H.equiv (e 1), lt_of_isotopy H ?_,
    hdet _ ▸ pos_of_mul_pos_right h0 ((hf 0).1 rfl).le,
    hdet _ ▸ neg_of_mul_pos_right h1 (not_lt.1 fun h2 => Bool.false_ne_true ((hf 1).2 h2))⟩
  rw [he, he]
  exact hp zero_lt_one

/-- Conversely, a positive point on the line with a negative one on its right is the product. -/
theorem isotopyClass_point_mul_star {S : FramedPoints 0} {x y : S.carrier} (h : x.1 0 < y.1 0)
    (hS : ∀ z, z = x ∨ z = y) (hx : S.framing.frame x 0 0 = 1) (hy : S.framing.frame y 0 0 = -1) :
    (point 0).isotopyClass * star (point 0).isotopyClass = S.isotopyClass := by
  obtain ⟨T, hT, hT'⟩ := exists_hasSigns_prod (k := 0) ![true, false]
  have hxy : y ≠ x := by
    rintro rfl
    exact h.false
  have he : Function.Bijective ![x, y] := by
    refine ⟨fun a b => ?_, fun z => (hS z).elim (fun h => ⟨0, h.symm⟩) fun h => ⟨1, h.symm⟩⟩
    fin_cases a <;> fin_cases b <;> simp [hxy, hxy.symm]
  have hdet (v : Fin 1 → EuclideanSpace ℝ (Fin 1)) : frameDet v = v 0 0 :=
    (frameDet_eq_det v).trans (Matrix.det_fin_one _)
  have h2 : S.HasSigns ![true, false] := by
    refine ⟨_, _, ⟨.ofBijective _ he, fun _ => rfl, fun _ => rfl⟩, ?_, fun a => ?_⟩
    · refine Fin.strictMono_iff_lt_succ.2 fun a => ?_
      fin_cases a
      exact h
    · fin_cases a <;> simp [hdet, hx, hy]
  exact (by simpa [signedPoint] using hT'.symm : _ = T.isotopyClass).trans
    (isotopyClass_eq_iff.2 (hT.isIsotopic h2))

theorem isFreeStarMonoidOn_point (k : ℕ) : IsFreeStarMonoidOn.{0} k (point k).isotopyClass :=
  ⟨fun hk => IsotopyClass.mul_comm_of_pos hk, fun _ _ _ hN y =>
    existsUnique_monoidHom (k.eq_zero_or_pos.imp_right hN) y⟩

/-- On the line the isotopy classes are the strings of positive and negative points. -/
theorem exists_mulEquiv_freeMonoid : ∃ e : IsotopyClass 0 ≃* FreeMonoid Bool,
    e (point 0).isotopyClass = .of true ∧ e (star (point 0).isotopyClass) = .of false := by
  let _ := IsFreeStarMonoidOn.wordStar
  obtain ⟨e, he, h⟩ := (isFreeStarMonoidOn_point 0).exists_mulEquiv IsFreeStarMonoidOn.words
  exact ⟨e, he, (h _).trans (congrArg star he)⟩

/-- In higher dimensions they are the pairs of numbers of positive and negative points. -/
theorem exists_mulEquiv_prod {k : ℕ} (hk : 0 < k) :
    ∃ e : IsotopyClass k ≃* Multiplicative ℕ × Multiplicative ℕ,
      e (point k).isotopyClass = (.ofAdd 1, 1) ∧
        e (star (point k).isotopyClass) = (1, .ofAdd 1) := by
  let _ := IsFreeStarMonoidOn.pairStar
  obtain ⟨e, he, h⟩ := (isFreeStarMonoidOn_point k).exists_mulEquiv (IsFreeStarMonoidOn.pairs hk)
  exact ⟨e, he, (h _).trans (congrArg star he)⟩

/-- In at least two dimensions every isotopy class consists of some number of positive points and
some number of negative ones, and the two numbers are unique. -/
theorem existsUnique_pow_mul_star_pow {k : ℕ} (hk : 0 < k) (a : IsotopyClass k) :
    ∃! p : ℕ × ℕ, a = (point k).isotopyClass ^ p.1 * star (point k).isotopyClass ^ p.2 := by
  let _ := IsFreeStarMonoidOn.pairStar
  obtain ⟨e, he, he'⟩ := (IsFreeStarMonoidOn.pairs hk).exists_mulEquiv
    (y := (point k).isotopyClass) ⟨fun hk => IsotopyClass.mul_comm_of_pos hk,
      fun N _ _ h => existsUnique_monoidHom (.inr (h hk))⟩
  have hs : e (1, .ofAdd 1) = star (point k).isotopyClass :=
    (he' (.ofAdd 1, 1)).trans (congrArg star he)
  have h (p : ℕ × ℕ) : e (.ofAdd p.1, .ofAdd p.2) =
      (point k).isotopyClass ^ p.1 * star (point k).isotopyClass ^ p.2 := by
    rw [← hs, ← he, ← map_pow, ← map_pow, ← map_mul]
    congr 1
    ext <;> simp
  simp only [← h, eq_comm (a := a)]
  exact (e.bijective.comp
    (Multiplicative.ofAdd.prodCongr Multiplicative.ofAdd).bijective).existsUnique a

end FurtherTheorems.FramedPoints
