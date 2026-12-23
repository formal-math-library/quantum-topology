/-
Shifted smoothings without boundary points: identities, isomorphisms and the shifts.
-/
import Canon.BarNatan.KhovanovComplex
import Canon.Lemmas.BarNatan.KhovanovDetect

/-!
# Isomorphisms between shifted closed smoothings

Khovanov's topological field theory tells the degree shifts of a smoothing without boundary
points apart: a morphism of degree `0` from `O{m}` to `O{m'}` that has a right inverse exists
only for `m = m'`.  In particular the formal direct sums with the one summand `O{m}` are not
zero objects, and they are isomorphic only for equal shifts.

## Main results

* `BarNatan.Cob3l.eq_zero_of_mem_homogeneous_of_comp_eq_id`: a homogeneous endomorphism with a
  right inverse has degree `0`.
* `BarNatan.ShiftedSmoothing.id_ne_zero`: the identity of `O{m}` is not zero.
* `BarNatan.ShiftedSmoothing.shift_eq_of_comp_eq_id`: a split monomorphism from `O{m}` to
  `O{m'}` forces `m = m'`.
* `BarNatan.ShiftedSmoothing.not_isZero_embedding_obj`,
  `BarNatan.ShiftedSmoothing.shift_eq_of_iso_embedding_obj`: the same for the formal direct sums
  with one summand.
* `BarNatan.Cob3l.khovanovCoeff_comp`, `BarNatan.Cob3l.khovanovCoeff_zsmul`: the matrix of a
  composite and of an integer multiple.
* `BarNatan.Cob3l.comp_ne_comp_of_not_dvd`: two morphisms whose matrices have their one non-zero
  entry in the same place differ by invertible morphisms of degree `0` only when the entries
  divide each other.
-/

open CategoryTheory

namespace BarNatan

namespace Cob3l

/-- The matrix, under Khovanov's topological field theory, of a morphism of `Cob3l 0` with a
right inverse sends no state to zero. -/
theorem exists_khovanovCoeff_ne_zero_of_comp_eq_id {O O' : Smoothing 0}
    (f : Cob3l.of O ⟶ Cob3l.of O') (g : Cob3l.of O' ⟶ Cob3l.of O) (h : f ≫ g = 𝟙 (Cob3l.of O))
    (S : Finset O.Loop) : ∃ S' : Finset O'.Loop, khovanovCoeff f S S' ≠ 0 := by
  by_contra hex
  have hall : ∀ S' : Finset O'.Loop, khovanovCoeff f S S' = 0 := fun S' =>
    by_contra fun h' => hex ⟨S', h'⟩
  have hz : (khovanovFunctor.map f).hom (Pi.single S 1) = 0 := funext fun S' => hall S'
  have h2 : khovanovFunctor.map f ≫ khovanovFunctor.map g = 𝟙 _ := by
    rw [← khovanovFunctor.map_comp, h, khovanovFunctor.map_id]
  have h3 : (khovanovFunctor.map g).hom ((khovanovFunctor.map f).hom (Pi.single S 1)) =
      Pi.single S 1 :=
    congrArg (fun φ : khovanovFunctor.obj (Cob3l.of O) ⟶ khovanovFunctor.obj (Cob3l.of O) =>
      φ.hom (Pi.single S 1)) h2
  rw [hz, map_zero] at h3
  have hS : (Pi.single S (1 : ℤ) : Finset O.Loop → ℤ) S = (0 : Finset O.Loop → ℤ) S :=
    congrFun h3.symm S
  rw [Pi.single_eq_same] at hS
  exact one_ne_zero hS

/-- An endomorphism of a smoothing without boundary points that is homogeneous of degree `d` and
has a right inverse has degree `d = 0`: its matrix sends no state to zero and moves the degrees
of the states by `d`, and the states of the lowest and of the highest degree have nowhere to
go. -/
theorem eq_zero_of_mem_homogeneous_of_comp_eq_id {O : Smoothing 0} {d : ℤ}
    (f g : Cob3l.of O ⟶ Cob3l.of O) (hf : f ∈ Cob3l.homogeneous O O d)
    (h : f ≫ g = 𝟙 (Cob3l.of O)) : d = 0 := by
  obtain ⟨S₁, h₁⟩ := exists_khovanovCoeff_ne_zero_of_comp_eq_id f g h ∅
  obtain ⟨S₂, h₂⟩ := exists_khovanovCoeff_ne_zero_of_comp_eq_id f g h Finset.univ
  have e₁ := stateDegree_eq_of_khovanovCoeff_ne_zero hf h₁
  have e₂ := stateDegree_eq_of_khovanovCoeff_ne_zero hf h₂
  have c₂ : S₂.card ≤ Fintype.card O.Loop := Finset.card_le_univ S₂
  simp only [Smoothing.stateDegree, Finset.card_empty, Finset.card_univ] at e₁ e₂
  omega

/-- The matrix of a composite is the product of the matrices. -/
theorem khovanovCoeff_comp {O O' O'' : Smoothing 0} (f : Cob3l.of O ⟶ Cob3l.of O')
    (g : Cob3l.of O' ⟶ Cob3l.of O'') (S : Finset O.Loop) (S'' : Finset O''.Loop) :
    khovanovCoeff (f ≫ g) S S'' =
      ∑ T : Finset O'.Loop, khovanovCoeff f S T * khovanovCoeff g T S'' := by
  classical
  let G : (Finset O'.Loop → ℤ) →ₗ[ℤ] (Finset O''.Loop → ℤ) := (khovanovFunctor.map g).hom
  let v : Finset O'.Loop → ℤ := (khovanovFunctor.map f).hom (Pi.single S 1)
  have hv : v = ∑ T : Finset O'.Loop, v T • Pi.single T (1 : ℤ) := by
    funext T'
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  have h1 : khovanovCoeff (f ≫ g) S S'' = G v S'' :=
    congrArg (fun h : khovanovFunctor.obj (Cob3l.of O) ⟶ khovanovFunctor.obj (Cob3l.of O'') =>
      h.hom (Pi.single S 1) S'') (khovanovFunctor.map_comp f g)
  rw [h1, hv, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [map_smul]
  rfl

/-- The matrix of an integer multiple. -/
theorem khovanovCoeff_zsmul {O O' : Smoothing 0} (n : ℤ) (f : Cob3l.of O ⟶ Cob3l.of O')
    (S : Finset O.Loop) (S' : Finset O'.Loop) :
    khovanovCoeff (n • f) S S' = n * khovanovCoeff f S S' :=
  congrArg (fun h : khovanovFunctor.obj (Cob3l.of O) ⟶ khovanovFunctor.obj (Cob3l.of O') =>
    h.hom (Pi.single S 1) S') (khovanovFunctor.map_zsmul (f := f) (r := n))

/-- Over the integers, two morphisms whose matrices under Khovanov's topological field theory
have their one non-zero entry in the same place differ by invertible morphisms of degree `0`
only when the entries divide each other: if the matrices of `h` and `h'` have the entries `c`
and `c'` between the states `S₀` and `S₁` and zeros elsewhere, `S₀` is the only state of its
degree and `c'` does not divide `c`, then `h' ≫ g = f ≫ h` holds for no morphism `g` and no
morphism `f` of degree `0` with a right inverse.  The entry of `f` at `S₀` divides `1`, and its
product with `c` is a multiple of `c'`. -/
theorem comp_ne_comp_of_not_dvd {O O' : Smoothing 0} {S₀ : Finset O.Loop} {S₁ : Finset O'.Loop}
    {c c' : ℤ} (h h' : Cob3l.of O ⟶ Cob3l.of O')
    (hh : ∀ T T', khovanovCoeff h T T' = if T = S₀ ∧ T' = S₁ then c else 0)
    (hh' : ∀ T T', khovanovCoeff h' T T' = if T = S₀ ∧ T' = S₁ then c' else 0)
    (hc : ¬ c' ∣ c) (hS : ∀ T : Finset O.Loop, O.stateDegree T = O.stateDegree S₀ → T = S₀)
    (f f' : Cob3l.of O ⟶ Cob3l.of O) (g : Cob3l.of O' ⟶ Cob3l.of O')
    (hf : f ∈ Cob3l.homogeneous O O 0) (hff' : f ≫ f' = 𝟙 (Cob3l.of O)) :
    h' ≫ g ≠ f ≫ h := by
  classical
  intro e
  have e1 : khovanovCoeff (h' ≫ g) S₀ S₁ = khovanovCoeff (f ≫ h) S₀ S₁ :=
    congrArg (fun φ => khovanovCoeff φ S₀ S₁) e
  rw [khovanovCoeff_comp, khovanovCoeff_comp,
    Finset.sum_eq_single S₁ (fun T _ hT => by rw [hh', if_neg (fun hn => hT hn.2), zero_mul])
      (fun hn => absurd (Finset.mem_univ S₁) hn),
    Finset.sum_eq_single S₀ (fun T _ hT => by rw [hh, if_neg (fun hn => hT hn.1), mul_zero])
      (fun hn => absurd (Finset.mem_univ S₀) hn),
    hh, hh', if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩] at e1
  have e2 : khovanovCoeff (f ≫ f') S₀ S₀ = khovanovCoeff (𝟙 (Cob3l.of O)) S₀ S₀ :=
    congrArg (fun φ => khovanovCoeff φ S₀ S₀) hff'
  rw [khovanovCoeff_id, if_pos rfl, khovanovCoeff_comp,
    Finset.sum_eq_single S₀ (fun T _ hT => by
      have h0 : khovanovCoeff f S₀ T = 0 := by
        by_contra hne
        exact hT (hS T ((stateDegree_eq_of_khovanovCoeff_ne_zero hf hne).trans (add_zero _)))
      rw [h0, zero_mul])
      (fun hn => absurd (Finset.mem_univ S₀) hn)] at e2
  exact hc ⟨khovanovCoeff g S₁ S₁ * khovanovCoeff f' S₀ S₀, by
    linear_combination (-khovanovCoeff f' S₀ S₀) * e1 - c * e2⟩

end Cob3l

namespace ShiftedSmoothing

/-- The identity of a shifted smoothing without boundary points is not zero. -/
theorem id_ne_zero (O : Smoothing 0) (m : ℤ) : (𝟙 (mk O m) : mk O m ⟶ mk O m) ≠ 0 := by
  intro h
  have h1 : (𝟙 (Cob3l.of O) : Cob3l.of O ⟶ Cob3l.of O) = 0 := congrArg Subtype.val h
  exact one_ne_zero ((Cob3l.zsmul_id_eq_zero_iff O 1).1 ((one_smul ℤ _).trans h1))

/-- A morphism between two shifts of a smoothing without boundary points that has a right
inverse exists only between equal shifts. -/
theorem shift_eq_of_comp_eq_id {O : Smoothing 0} {m m' : ℤ} (f : mk O m ⟶ mk O m')
    (g : mk O m' ⟶ mk O m) (h : f ≫ g = 𝟙 (mk O m)) : m = m' :=
  sub_eq_zero.1 (Cob3l.eq_zero_of_mem_homogeneous_of_comp_eq_id f.1 g.1 f.2
    (congrArg Subtype.val h))

/-- The formal direct sum with the one summand `O{m}`, for a smoothing `O` without boundary
points, is not a zero object. -/
theorem not_isZero_embedding_obj (O : Smoothing 0) (m : ℤ) :
    ¬ Limits.IsZero ((Mat_.embedding (ShiftedSmoothing 0)).obj (mk O m)) := by
  intro h
  have h0 : 𝟙 ((Mat_.embedding (ShiftedSmoothing 0)).obj (mk O m)) = 0 := h.eq_of_src _ _
  have h1 : (𝟙 (mk O m) : mk O m ⟶ mk O m) = 0 :=
    (Mat_.id_apply_self ((Mat_.embedding (ShiftedSmoothing 0)).obj (mk O m)) PUnit.unit).symm.trans
      (congrFun (congrFun h0 PUnit.unit) PUnit.unit)
  exact id_ne_zero O m h1

/-- The formal direct sums with the one summand `O{m}` and with the one summand `O{m'}`, for a
smoothing `O` without boundary points, are isomorphic only for `m = m'`. -/
theorem shift_eq_of_iso_embedding_obj {O : Smoothing 0} {m m' : ℤ}
    (e : (Mat_.embedding (ShiftedSmoothing 0)).obj (mk O m) ≅
      (Mat_.embedding (ShiftedSmoothing 0)).obj (mk O m')) : m = m' := by
  refine shift_eq_of_comp_eq_id (e.hom PUnit.unit PUnit.unit) (e.inv PUnit.unit PUnit.unit) ?_
  have h1 : (e.hom ≫ e.inv) PUnit.unit PUnit.unit = 𝟙 (mk O m) :=
    (congrFun (congrFun e.hom_inv_id PUnit.unit) PUnit.unit).trans
      (Mat_.id_apply_self ((Mat_.embedding (ShiftedSmoothing 0)).obj (mk O m)) PUnit.unit)
  have h2 : (e.hom ≫ e.inv) PUnit.unit PUnit.unit =
      e.hom PUnit.unit PUnit.unit ≫ e.inv PUnit.unit PUnit.unit :=
    (Mat_.comp_apply e.hom e.inv PUnit.unit PUnit.unit).trans
      (Fintype.sum_eq_single PUnit.unit fun x hx => (hx rfl).elim)
  exact h2.symm.trans h1

end ShiftedSmoothing

end BarNatan
