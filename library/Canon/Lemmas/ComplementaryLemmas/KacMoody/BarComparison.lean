/-
For symmetric scalars every diagram of Rouquier's 2-Kac–Moody algebra is its own double mate.
-/
import Canon.Lemmas.ComplementaryLemmas.KacMoody.BarCrossing
import Canon.Lemmas.ComplementaryLemmas.KacMoody.Pivotal
import Canon.Lemmas.KacMoody.Brundan.LeftDuality
import Canon.Lemmas.KacMoody.Brundan.PhiChi

/-!
# The double duals in `A` for symmetric scalars

Let `t_ij` be the coefficient of `u ^ (-a_ij)` in `Q_ij`. In Rouquier's 2-Kac–Moody algebra `A`
take the candidates `η̂` and `ε̃` for the unit and the counit of a second adjunction. When the
scalars `(-1)^{a_ij} t_ij` are symmetric in `i` and `j`, every diagram is then its own double mate:
it is pivotal in the sense of `ComplementaryLemmas.BarPrime.IsPivotal`
(`ComplementaryLemmas.BarPrime.isPivotal_of_mem_cells`). For dots and for crossings of one colour this is
the cyclicity in the library's proof of Brundan's theorem, for crossings of two colours it is
`ComplementaryLemmas.BarPrime.smul_doubleDual_cross_sub_mem_rel`, and the entries `ψ`, `φ_n`, `χ_n` of the
inverses of Rouquier's maps are spans of diagrams made of dots, crossings, units and counits.
-/

universe u v w

open PresentedBicategory KacMoody

namespace ComplementaryLemmas.BarPrime

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {h : I → X →+ ℤ}

/-- The signs do not change along a strand of the same colour. -/
theorem signs_add_self {i : I} (hα : h i (α i) = 2) (lam : X) :
    signs k h (lam + α i) i = signs k h lam i := by
  rw [signs, signs, map_add, hα, add_right_comm, zpow_add]
  simp

section Leftward

variable {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (InvGen h)))}
  {Q : I → I → MvPolynomial (Fin 2) k} (C : QuantumGroup.CartanDatum I)

/-- For `i ≠ j`, the leftward crossing `(F_j E_i η'_j) ; (F_j τ_ij F_j) ; (ε'_j E_i F_j)` is
`r_ji` times the generator `ψ_ij`, for bubble parameters `c` with
`r_ij c (λ + α_j) i = t_ij c λ i`. -/
theorem lunit_cross_lcounit [HasCoreRel α Q R] [HasInvRel α h R]
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ₀ : ∀ i, Q i i = 0)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (c : X → I → kˣ) (hc₀ : ∀ lam i, c (lam + α i) i = c lam i) (r : I → I → kˣ)
    (hc : ∀ lam i j, i ≠ j → r i j * c (lam + α j) i = t i j * c lam i)
    (a : X) (ur : List (Letter I)) {i j : I} (hij : i ≠ j) (v : List (Letter I))
    (f : Fam k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h)) R a) :
    ZlunitA c a ((1, i) :: (-1, j) :: ur) j v (Zcross a ((-1, j) :: ur) i j ((-1, j) :: v)
      (ZlcounitA c a ur j ((1, i) :: (-1, j) :: v) f)) = (r j i : k) • Zpsi a ur i j v f := by
  have hα' : h j (α j) = 2 := by rw [hα, C.cartan_diag]
  rw [← ZlcounitA_P a ur ur j ((1, i) :: (-1, j) :: v) ((1, i) :: (-1, j) :: v) rfl f,
    ← Zsigma_Zpsi_of_ne a ur hij v f, sw_lcounit_sigma_0,
    lunit_cross_sigma C hα hQsymm hQ t ht c r hc a ((-1, j) :: ur) hij v,
    ZlunitA_ZlcounitA' hQ₀ hα' (fun lam => hc₀ lam j), P_Zpsi a _ _ _ _ _ _ rfl]

/-- The leftward crossing of two different colours in Rouquier's 2-category `A`, with the candidates
for the second adjunction, is `(-1)^{a_ji} t_ji` times the generator `ψ_ij`. -/
theorem subst_imgUA_sigma'_sub_mem_rel
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ₀ : ∀ i, Q i i = 0)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (lam : X) {i j : I} (hij : i ≠ j) :
    subst (imgUA k α h (signs k h)) (sigma' k α lam i j) -
        ((t j i * (-1) ^ C.cartan j i : kˣ) : k) • psi k h lam i j ∈
      A.rel α h k Q lam [(-1, j), (1, i)] [(1, i), (-1, j)] := by
  refine A.mem_rel_of_P_rep (sub_mem (subst_mem_cells (imgUA_mem_cells k α h (signs k h))
    (sigma'_mem_cells lam i j)) (Submodule.smul_mem _ _ (psi_mem_cells h lam i j))) fun f => ?_
  have e1 := rep_whisk_psi (R := fun lam x y => coreRel k α Q lam x y ∪ invRel k α h lam x y)
    k α lam lam [] [] i j rfl
  rw [whisk_nil] at e1
  rw [map_sub, map_smul, e1, sigma', map_mul, map_mul, map_mul, map_mul, rep_subst_imgUA_gen_lunit,
    rep_subst_imgUA_gen_cross, rep_subst_imgUA_gen_lcounit]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append]
  rw [lunit_cross_lcounit C hα hQ₀ hQsymm hQ t ht (signs k h)
    (fun lam i => signs_add_self (by rw [hα, C.cartan_diag]) lam)
    (fun l m => t l m * (-1) ^ C.cartan l m) (fun mu l m _ => signs_add C hα t mu l m) lam [] hij,
    sub_self, map_zero]

end Leftward

section Comparison

variable (C : QuantumGroup.CartanDatum I) (Q : I → I → MvPolynomial (Fin 2) k)

variable (h α) in
/-- The relations between diagrams of `Ā′` that hold in `A` when the candidates `η̂` and `ε̃` are
taken for the second adjunction. -/
def elimRel (lam : X) (x y : List (Letter I)) : Set (PreCell k (Letter I) (Gen I X (BarGen h))) :=
  {ρ | subst (elim k α h) ρ ∈ A.rel α h k Q lam x y}

variable {Q} {lam : X} {x y : List (Letter I)} {m n : PreCell k (Letter I) (Gen I X (BarGen h))}

/-- Two spans of diagrams of `Ā′` are congruent when they are equal in `A` with the candidates for
the second adjunction. -/
theorem eqv_of_subst_elim (hm : m ∈ Cells k α h lam x y) (hn : n ∈ Cells k α h lam x y)
    (e : subst (elim k α h) (m - n) ∈ A.rel α h k Q lam x y) :
    Cong k α h (elimRel α h Q) lam x y m n :=
  mem_ideal_of_mem e (sub_mem hm hn)

/-- Congruent spans of diagrams of `Ā′` are equal in `A` with the candidates for the second
adjunction. -/
theorem subst_elim_of_eqv (e : Cong k α h (elimRel α h Q) lam x y m n) :
    subst (elim k α h) (m - n) ∈ A.rel α h k Q lam x y :=
  subst_mem_ideal (elim_mem_cells k α h) (fun _ _ _ _ hρ _ => hρ) e

/-- A common relation of the 2-categories is a relation of `A`. -/
theorem coreRel_mem_rel {ρ : PreCell k (Letter I) (Gen I X (InvGen h))}
    (hρ : ρ ∈ coreRel k α Q lam x y) : ρ ∈ A.rel α h k Q lam x y :=
  mem_ideal_of_mem (Or.inl hρ) (coreRel_subset_cells Q lam x y hρ)

/-- The first zigzag identity of a letter in `A`. -/
theorem eqv_zigzag_left (hQ₀ : ∀ i, Q i i = 0) (hα : ∀ i, h i (α i) = 2) (l : Letter I) (lam : X) :
    Cong k α h (elimRel α h Q) lam [l] [l]
      (gen k α lam [l] (Gen.unitOf h l) [] * gen k α lam [] (Gen.counitOf h l) [l]) 1 := by
  refine eqv_of_subst_elim (mul_mem_cells (gen_unitOf_mem_cells h lam [l] l [])
    (gen_counitOf_mem_cells h lam [] l [l])) (one_mem_cells _ _) ?_
  obtain ⟨e, i⟩ := l
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [unitOf_E, counitOf_E, map_sub, map_mul, subst_elim_gen_unit, subst_elim_gen_counit, map_one]
    exact coreRel_mem_rel (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, rfl, rfl, rfl⟩))))))))
  · have e := subst_imgUA_lunit_lcounit_sub_mem_rel' Q hQ₀ (hα i) (c := signs k h)
      (signs_add_self (hα i)) lam
    rw [← subst_elim_mapEx_inr] at e
    simpa [unitOf_F, counitOf_F, gen, Gen.unitL, Gen.counitL] using e

/-- The second zigzag identity of a letter in `A`. -/
theorem eqv_zigzag_right (hQ₀ : ∀ i, Q i i = 0) (hα : ∀ i, h i (α i) = 2) (l : Letter I) (mu : X) :
    Cong k α h (elimRel α h Q) mu [dualLetter l] [dualLetter l]
      (gen k α mu [] (Gen.unitOf h l) [dualLetter l] *
        gen k α mu [dualLetter l] (Gen.counitOf h l) []) 1 := by
  refine eqv_of_subst_elim (mul_mem_cells (gen_unitOf_mem_cells h mu [] l [dualLetter l]) ?_)
    (one_mem_cells _ _) ?_
  · simpa using gen_counitOf_mem_cells (k := k) (α := α) h mu [dualLetter l] l []
  obtain ⟨e, i⟩ := l
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [unitOf_E, counitOf_E, map_sub, map_mul, subst_elim_gen_unit, subst_elim_gen_counit, map_one]
    exact coreRel_mem_rel (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨i, rfl, rfl, rfl⟩))))))))
  · have e := subst_imgUA_lunit_lcounit_sub_mem_rel Q hQ₀ (hα i) (c := signs k h)
      (signs_add_self (hα i)) mu
    rw [← subst_elim_mapEx_inr] at e
    simpa [unitOf_F, counitOf_F, gen, Gen.unitL, Gen.counitL, dualLetter] using e

/-- Renaming the unit of the second adjunction of Khovanov and Lauda as that of `Ā′`. -/
theorem mapEx_inr_gen_lunit (lam : X) (u : List (Letter I)) (i : I) (v : List (Letter I)) :
    mapEx k Sum.inr (gen k α lam u (Gen.lunit i) v) = gen k α lam u (Gen.unitL h i) v := by
  simp [gen, Gen.unitL]

/-- Renaming the counit of the second adjunction of Khovanov and Lauda as that of `Ā′`. -/
theorem mapEx_inr_gen_lcounit (lam : X) (u : List (Letter I)) (i : I) (v : List (Letter I)) :
    mapEx k Sum.inr (gen k α lam u (Gen.lcounit i) v) = gen k α lam u (Gen.counitL h i) v := by
  simp [gen, Gen.counitL]

/-- The dot is pivotal in `A`. -/
theorem isPivotal_dot (hQ₀ : ∀ i, Q i i = 0) (hα : ∀ i, h i (α i) = 2) (lam : X) (i : I) :
    IsPivotal k α h (elimRel α h Q) lam [(1, i)] [(1, i)] (gen k α lam [] (Gen.dot i) []) := by
  have hf : gen k α lam [] (Gen.dot i) [] ∈ Cells k α h lam [(1, i)] [(1, i)] :=
    gen_dot_mem_cells lam [] i []
  refine isPivotal_of_mates (eqv_zigzag_left hQ₀ hα) (eqv_zigzag_right hQ₀ hα) hf rfl rfl
    (eqv_of_subst_elim (dualCell_mem_cells h rfl hf) (leftMate_mem_cells hf rfl) ?_)
  have e := subst_imgUA_cyclic_dot_mem_rel_of Q hQ₀ (hα i) (c := signs k h)
    (signs_add_self (hα i)) (wordAct (act α) [(1, i)] lam)
  rw [← subst_elim_mapEx_inr] at e
  simp only [map_sub, map_mul, mapEx_gen_unit, mapEx_gen_dot, mapEx_gen_counit,
    mapEx_inr_gen_lunit, mapEx_inr_gen_lcounit] at e
  simpa [unitOf_F, counitOf_F, unitOf_E, counitOf_E, gen, dualLetter,
    dualCell, leftMate, unitCell, counitCell, dualWord, whisk_whisk] using e

/-- The crossing of two strands of one colour is pivotal in `A`. -/
theorem isPivotal_cross_self (hQ₀ : ∀ i, Q i i = 0) (hα : ∀ i, h i (α i) = 2) (lam : X) (i : I) :
    IsPivotal k α h (elimRel α h Q) lam [(1, i), (1, i)] [(1, i), (1, i)]
      (gen k α lam [] (Gen.cross i i) []) := by
  have hf : gen k α lam [] (Gen.cross i i) [] ∈ Cells k α h lam [(1, i), (1, i)] [(1, i), (1, i)] :=
    gen_cross_mem_cells lam [] i i []
  refine isPivotal_of_mates (eqv_zigzag_left hQ₀ hα) (eqv_zigzag_right hQ₀ hα) hf rfl rfl
    (eqv_of_subst_elim (dualCell_mem_cells h rfl hf) (leftMate_mem_cells hf rfl) ?_)
  have e := subst_imgUA_cyclic_cross_mem_rel_self (Q := Q) hQ₀ (hα i) (signs k h)
    (signs_add_self (hα i)) (wordAct (act α) [(1, i), (1, i)] lam)
  rw [← subst_elim_mapEx_inr] at e
  simp only [map_sub, map_mul, mapEx_gen_unit, mapEx_gen_cross, mapEx_gen_counit,
    mapEx_inr_gen_lunit, mapEx_inr_gen_lcounit] at e
  simpa [unitOf_F, counitOf_F, unitOf_E, counitOf_E, gen, dualLetter,
    dualCell, leftMate, unitCell, counitCell, dualWord, whisk_whisk, mul_assoc] using e

/-- The crossing of two different colours is pivotal in `A` when the scalars `(-1)^{a_ij} t_ij` are
symmetric. -/
theorem isPivotal_cross_of_ne
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ₀ : ∀ i, Q i i = 0)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (lam : X) {i j : I} (hij : i ≠ j)
    (hs : t i j * (-1) ^ C.cartan i j = t j i * (-1) ^ C.cartan j i) :
    IsPivotal k α h (elimRel α h Q) lam [(1, i), (1, j)] [(1, j), (1, i)]
      (gen k α lam [] (Gen.cross i j) []) := by
  have hf : gen k α lam [] (Gen.cross i j) [] ∈ Cells k α h lam [(1, i), (1, j)] [(1, j), (1, i)] :=
    gen_cross_mem_cells lam [] i j []
  have hxy : wordAct (act α) [(1, i), (1, j)] lam = wordAct (act α) [(1, j), (1, i)] lam := by
    simp [wordAct, act, add_right_comm]
  refine isPivotal_of_doubleDual (eqv_zigzag_left hQ₀ fun i => by rw [hα, C.cartan_diag]) hf hxy
    (eqv_of_subst_elim (doubleDual_mem_cells h hxy hf) hf ?_)
  have e := Submodule.smul_mem _ (((t j i * (-1) ^ C.cartan j i)⁻¹ : kˣ) : k)
    (smul_doubleDual_cross_sub_mem_rel C hα hQ₀ hQsymm hQ t ht lam hij)
  rwa [hs, ← smul_sub, smul_smul, Units.inv_mul, one_smul, ← subst_elim_gen_cross, ← map_sub] at e

variable (k α) in
/-- A generator of Khovanov and Lauda is a diagram. -/
theorem ι_mem_cells_leftGen (g : Gen I X (LeftGen I X)) :
    FreeAlgebra.ι k (([] : List (Letter I)), g, ([] : List (Letter I))) ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (Gen.reg leftReg g) (Gen.dom leftDom g) (Gen.cod leftCod g) := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩
  · exact gen_dot_mem_cells lam [] i []
  · exact gen_cross_mem_cells lam [] i j []
  · exact gen_unit_mem_cells lam [] i []
  · exact gen_counit_mem_cells lam [] i []
  · exact gen_lunit_mem_cells lam [] i []
  · exact gen_lcounit_mem_cells lam [] i []

variable (k α h) in
/-- A generator of Khovanov and Lauda, read as a generator of `Ā′`, is a diagram. -/
theorem ι_mapEx_inr_mem_cells (g : Gen I X (LeftGen I X)) :
    FreeAlgebra.ι k (([] : List (Letter I)), Gen.mapEx (Sum.inr : LeftGen I X → BarGen h) g,
        ([] : List (Letter I))) ∈
      Cells k α h (Gen.reg leftReg g) (Gen.dom leftDom g) (Gen.cod leftCod g) := by
  have e := mapEx_mem_cells (Sum.inr : LeftGen I X → BarGen h) (regEx' := barReg h)
    (domEx' := barDom h) (codEx' := barCod h) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (ι_mem_cells_leftGen k α g)
  simpa using e

variable (k α h) in
/-- A generator of `Ā′` is a diagram. -/
theorem ι_mem_cells_barGen (g : Gen I X (BarGen h)) :
    FreeAlgebra.ι k (([] : List (Letter I)), g, ([] : List (Letter I))) ∈
      Cells k α h (Gen.reg (barReg h) g) (Gen.dom (barDom h) g) (Gen.cod (barCod h) g) := by
  rcases g with p | p | p | p | e | e
  · exact ι_mapEx_inr_mem_cells k α h (Sum.inl p)
  · exact ι_mapEx_inr_mem_cells k α h (Sum.inr (Sum.inl p))
  · exact ι_mapEx_inr_mem_cells k α h (Sum.inr (Sum.inr (Sum.inl p)))
  · exact ι_mapEx_inr_mem_cells k α h (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))
  · exact ι_mapEx_inl_mem_cells h (Gen.extra e)
  · exact ι_mapEx_inr_mem_cells k α h (Gen.extra e)

/-- Every diagram made of dots, crossings and the units and counits of the two adjunctions is
pivotal in `A`, when the scalars `(-1)^{a_ij} t_ij` are symmetric. -/
theorem isPivotal_mapEx_inr
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ₀ : ∀ i, Q i i = 0)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (hs : ∀ i j, i ≠ j → t i j * (-1) ^ C.cartan i j = t j i * (-1) ^ C.cartan j i)
    {m : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y) :
    IsPivotal k α h (elimRel α h Q) lam x y (mapEx k Sum.inr m) := by
  have hα' : ∀ i, h i (α i) = 2 := fun i => by rw [hα, C.cartan_diag]
  have hZ := eqv_zigzag_left (k := k) (Q := Q) hQ₀ hα'
  have hZ' := eqv_zigzag_right (k := k) (Q := Q) hQ₀ hα'
  have e : ∀ (g : X → Gen I X (BarGen h)) (mu : X),
      FreeAlgebra.ι k (([] : List (Letter I)), g mu, ([] : List (Letter I))) =
        gen k α mu [] g [] := fun g mu => by simp [gen]
  rw [mapEx_eq_subst]
  refine isPivotal_subst (ι_mapEx_inr_mem_cells k α h) (fun g _ => ?_) hm
  rcases g with ⟨i, mu⟩ | ⟨i, j, mu⟩ | ⟨i, mu⟩ | ⟨i, mu⟩ | ⟨i, mu⟩ | ⟨i, mu⟩
  · exact (e (Gen.dot i) mu).symm ▸ isPivotal_dot hQ₀ hα' mu i
  · by_cases hij : i = j
    · subst hij
      exact (e (Gen.cross i i) mu).symm ▸ isPivotal_cross_self hQ₀ hα' mu i
    · exact (e (Gen.cross i j) mu).symm ▸
        isPivotal_cross_of_ne C hα hQ₀ hQsymm hQ t ht mu hij (hs i j hij)
  · have p := isPivotal_unitOf hZ hZ' ((1 : ℤˣ), i) mu
    rw [unitOf_E, ← e] at p
    exact p
  · have p := isPivotal_counitOf hZ hZ' ((1 : ℤˣ), i) mu
    rw [counitOf_E, ← e] at p
    exact p
  · have p := isPivotal_unitOf hZ hZ' ((-1 : ℤˣ), i) mu
    rw [unitOf_F, ← e] at p
    exact p
  · have p := isPivotal_counitOf hZ hZ' ((-1 : ℤˣ), i) mu
    rw [counitOf_F, ← e] at p
    exact p

/-- A diagram of `A` that is equal to a span of diagrams made of dots, crossings and the units and
counits of the two adjunctions is pivotal. -/
theorem isPivotal_mapEx_inl {m : PreCell k (Letter I) (Gen I X (InvGen h))}
    {m' : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hm : m ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h)) (Gen.cod (invCod h))
      lam x y)
    (hm' : m' ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y)
    (hp : IsPivotal k α h (elimRel α h Q) lam x y (mapEx k Sum.inr m'))
    (e : subst (imgUA k α h (signs k h)) m' - m ∈ A.rel α h k Q lam x y) :
    IsPivotal k α h (elimRel α h Q) lam x y (mapEx k Sum.inl m) := by
  refine hp.congr (eqv_of_subst_elim (mapEx_inl_mem_cells h hm)
    (mapEx_mem_cells _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hm') ?_)
  rw [map_sub, subst_elim_mapEx_inl, subst_elim_mapEx_inr, ← neg_sub]
  exact neg_mem e

/-- Every diagram of `Ā′` is pivotal in `A`, when the scalars `(-1)^{a_ij} t_ij` are symmetric. -/
theorem isPivotal_of_mem_cells
    (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ₀ : ∀ i, Q i i = 0)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (hQ : ∀ i j, i ≠ j →
      MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j] (Q i j)
        (-(2 * C.pairing i j)))
    (t : I → I → kˣ)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (hs : ∀ i j, i ≠ j → t i j * (-1) ^ C.cartan i j = t j i * (-1) ^ C.cartan j i)
    (hm : m ∈ Cells k α h lam x y) : IsPivotal k α h (elimRel α h Q) lam x y m := by
  have hα' : ∀ i, h i (α i) = 2 := fun i => by rw [hα, C.cartan_diag]
  have hp : ∀ {lam x y} {m : PreCell k (Letter I) (Gen I X (LeftGen I X))},
      m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam x y →
        IsPivotal k α h (elimRel α h Q) lam x y (mapEx k Sum.inr m) := fun hm =>
    isPivotal_mapEx_inr C hα hQ₀ hQsymm hQ t ht hs hm
  have key : ∀ e : InvGen h, IsPivotal k α h (elimRel α h Q) (invReg h e) (invDom h e) (invCod h e)
      (mapEx k Sum.inl (FreeAlgebra.ι k (([] : List (Letter I)), Gen.extra e,
        ([] : List (Letter I))))) := by
    intro e
    rcases e with ⟨i, j, mu⟩ | ⟨⟨i, mu⟩, n⟩ | ⟨⟨i, mu⟩, n⟩
    · by_cases hij : i = j
      · subst hij
        have c1 := imgAU_mem_cells k α h (signs k h) (Gen.extra (Sum.inl (i, i, mu)))
        exact isPivotal_mapEx_inl (psi_mem_cells h mu i i) c1 (hp c1)
          (subst_imgUA_imgAU_psi_sub_mem_rel_self hQ₀ (hα' i) (signs k h) (signs_add_self (hα' i))
            mu)
      · have c1 := Submodule.smul_mem _ (((t j i * (-1) ^ C.cartan j i)⁻¹ : kˣ) : k)
          (sigma'_mem_cells (k := k) (α := α) mu i j)
        refine isPivotal_mapEx_inl (psi_mem_cells h mu i j) c1 (hp c1) ?_
        have e := Submodule.smul_mem _ (((t j i * (-1) ^ C.cartan j i)⁻¹ : kˣ) : k)
          (subst_imgUA_sigma'_sub_mem_rel C hα hQ₀ hQsymm hQ t ht mu hij)
        rwa [smul_sub, smul_smul, Units.inv_mul, one_smul, ← map_smul] at e
    · have c1 := imgAU_mem_cells k α h (signs k h) (Gen.extra (Sum.inr (Sum.inl ⟨(i, mu), n⟩)))
      exact isPivotal_mapEx_inl (phi_mem_cells h mu i n) c1 (hp c1)
        (A.subst_imgUA_imgAU_phi_sub_mem_rel k α h (signs k h) Q mu i n)
    · have c1 := imgAU_mem_cells k α h (signs k h) (Gen.extra (Sum.inr (Sum.inr ⟨(i, mu), n⟩)))
      exact isPivotal_mapEx_inl (chi_mem_cells h mu i n) c1 (hp c1)
        (A.subst_imgUA_imgAU_chi_sub_mem_rel k α h (signs k h) Q mu i n)
  have key' : ∀ g : Gen I X (LeftGen I X), IsPivotal k α h (elimRel α h Q) (Gen.reg leftReg g)
      (Gen.dom leftDom g) (Gen.cod leftCod g) (FreeAlgebra.ι k (([] : List (Letter I)),
        Gen.mapEx Sum.inr g, ([] : List (Letter I)))) := fun g => by
    have e := hp (ι_mem_cells_leftGen k α g)
    rwa [mapEx_ι] at e
  rw [← subst_ι_self m]
  refine isPivotal_subst (ι_mem_cells_barGen k α h) (fun g _ => ?_) hm
  rcases g with p | p | p | p | e | e
  · exact key' (Sum.inl p)
  · exact key' (Sum.inr (Sum.inl p))
  · exact key' (Sum.inr (Sum.inr (Sum.inl p)))
  · exact key' (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))
  · have e' := key e
    rw [mapEx_ι] at e'
    exact e'
  · exact key' (Gen.extra e)

end Comparison

end ComplementaryLemmas.BarPrime
