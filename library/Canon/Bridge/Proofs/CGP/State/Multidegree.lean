/-
The multidegrees of the vector spaces of decorated surfaces in the two parts of the library.
-/
import Canon.Bridge.Proofs.CGP.State.Space
import Canon.CGP.GradedStateSpace
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.StateMaps
import Canon.Other.Proofs.TQFT.NonSemisimple.GradedStateSpace

/-!
# Multidegrees in the two parts of the library

An isomorphism of a vector space of this library with a state space of the other that takes the
degree shifts of fillings by `φ` to those of their translations by `-φ`, read along a numbering
of the components, takes the part of the multidegree `k` to the part of the multidegree `-k`:
the class of the translation is negated, and with it the function of a degree cylinder.

## Main results

* `CGP.StateSpace.degreeMap_mk`: the map of a degree cylinder on the vector of a filling.
* `CGP.degreeFactor_neg`: the eigenvalues in the two parts of the library.
* `CGP.map_multidegreePart_eq`: the parts of the multidegrees correspond.
* `CGP.map_gradedMultidegreePart_eq`: so do those of the graded spaces.
-/

noncomputable section

namespace CGP

variable {r : ℕ}

/-- The factor of the multidegree `-k` at `-φ` in the other part of the library, both read along a
numbering, is the scalar of the multidegree `k` at `φ`. -/
theorem degreeFactor_neg {n n' : ℕ} (σ : Fin n' ≃ Fin n) (k : Fin n → ℤ) (φ : Fin n → ℂ) :
    Canon.degreeFactor r (fun i => -k (σ i)) (fun i => -φ (σ i)) = multidegreeScalar r k φ := by
  rw [Canon.degreeFactor, multidegreeScalar]
  show qPow r _ = qPow r _
  congr 1
  rw [← Equiv.sum_comp σ fun i => (k i : ℂ) * φ i, Canon.halfOrder, neg_mul]
  simp

variable [NeZero r]

/-- The map of a degree cylinder takes the vector of a filling to that of its shift. -/
theorem StateSpace.degreeMap_mk {S E : DecoratedSurface r} [IsEmpty E.surface.carrier]
    (φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (M : DecoratedCobordism E S) :
    StateSpace.degreeMap S φ (StateSpace.of M) = StateSpace.of (M.degreeShift φ) := by
  refine congrArg Submodule.Quotient.mk ?_
  exact Finsupp.mapDomain_single

variable [r.AtLeastTwo] {P : Canon.StatePairing r} {S : DecoratedSurface r}
  {S' : Canon.DecoratedSurface r}

omit [NeZero r] in
/-- A map of a degree cylinder of the other part of the library takes the class of a state to that of its
shift. -/
theorem isStateSpaceMap_apply_vector_of_isDegreeCylinder
    {ϕ : Fin S'.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {M : Canon.DecoratedCobordism S' S'} (hM : M.IsDegreeCylinder ϕ)
    {f : Canon.decoratedStateSpace P S' →ₗ[ℂ] Canon.decoratedStateSpace P S'}
    (hf : Canon.IsStateSpaceMap P M f)
    (W : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r) S') :
    f (Canon.universalSpace.vector (P S') W) =
      Canon.universalSpace.vector (P S') (W.degreeShift ϕ) :=
  (hf W).2 _ ((W.isComposite_degreeCylinder _).of_isDiffeomorphic
    (Canon.DecoratedCobordism.isDiffeomorphic_refl W) hM.isDiffeomorphic_degreeCylinder.symm
    (Canon.DecoratedCobordism.isDiffeomorphic_refl _))

/-- An isomorphism that takes vectors to classes of translations, and shifts of fillings by `φ`
to shifts by `-φ`, intertwines the maps of the degree cylinders. -/
theorem StateSpace.equiv_degreeMap {e : StateSpace r S ≃ₗ[ℂ] Canon.decoratedStateSpace P S'}
    {Φ : Filling S → Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r) S'}
    (he : ∀ (E : DecoratedSurface r) (hE : IsEmpty E.surface.carrier) (M : DecoratedCobordism E S),
      e (StateSpace.of M) = Canon.universalSpace.vector (P S') (Φ ⟨⟨E, hE⟩, M⟩))
    {σ : Fin S'.numComponents → Fin S.numComponentsB}
    {φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hshift : ∀ M, Canon.universalSpace.vector (P S') (Φ (M.degreeShift φ)) =
      Canon.universalSpace.vector (P S') ((Φ M).degreeShift fun i => -φ (σ i)))
    {f : Canon.decoratedStateSpace P S' →ₗ[ℂ] Canon.decoratedStateSpace P S'}
    (hf : ∀ W, f (Canon.universalSpace.vector (P S') W) =
      Canon.universalSpace.vector (P S') (W.degreeShift fun i => -φ (σ i)))
    (x : StateSpace r S) : e (StateSpace.degreeMap S φ x) = f (e x) := by
  have h : e.toLinearMap ∘ₗ StateSpace.degreeMap S φ = f ∘ₗ e.toLinearMap := by
    refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun M => LinearMap.ext_ring ?_)
    obtain ⟨⟨E, hE⟩, M⟩ := M
    have := hE
    show e (StateSpace.degreeMap S φ (StateSpace.of M)) = f (e (StateSpace.of M))
    rw [StateSpace.degreeMap_mk, he _ hE, he _ hE, hf]
    exact hshift ⟨⟨E, hE⟩, M⟩
  exact LinearMap.congr_fun h x

/-- **The parts of the multidegrees in the two parts of the library.**  An isomorphism that takes vectors to
classes of translations and shifts by `φ` to shifts by `-φ` takes the part of the multidegree `k`
to the part of the multidegree `-k`. -/
theorem map_multidegreePart_eq {e : StateSpace r S ≃ₗ[ℂ] Canon.decoratedStateSpace P S'}
    {Φ : Filling S → Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r) S'}
    (he : ∀ (E : DecoratedSurface r) (hE : IsEmpty E.surface.carrier) (M : DecoratedCobordism E S),
      e (StateSpace.of M) = Canon.universalSpace.vector (P S') (Φ ⟨⟨E, hE⟩, M⟩))
    (σ : Fin S'.numComponents ≃ Fin S.numComponentsB)
    (hshift : ∀ φ M, Canon.universalSpace.vector (P S') (Φ (M.degreeShift φ)) =
      Canon.universalSpace.vector (P S') ((Φ M).degreeShift fun i => -φ (σ i)))
    (hmap : ∀ ϕ, ∃ f, Canon.IsStateSpaceMap P (S'.degreeCylinder ϕ) f)
    {k : Fin S.numComponentsB → ℤ} {k' : Fin S'.numComponents → ℤ}
    (hk : ∀ i, k' i = -k (σ i)) :
    (multidegreePart S k).map e.toLinearMap = Canon.multidegreePart P S' k' := by
  obtain rfl : k' = fun i => -k (σ i) := funext hk
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, multidegreePart, Submodule.mem_iInf]
  simp only [Module.End.mem_eigenspace_iff]
  constructor
  · intro h ϕ M f hM hf
    have hϕ : (fun i => -(fun j => -ϕ (σ.symm j)) (σ i)) = ϕ := by
      funext i
      simp
    have hd := degreeFactor_neg (r := r) σ k fun j => -ϕ (σ.symm j)
    rw [hϕ] at hd
    rw [hd, ← map_smul e, ← h]
    refine (StateSpace.equiv_degreeMap he (hshift _) (fun W => ?_) x).symm
    rw [isStateSpaceMap_apply_vector_of_isDegreeCylinder hM hf W]
    congr 2
    funext i
    simp
  · intro h φ
    obtain ⟨f, hf⟩ := hmap fun i => ((-φ (σ i) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    refine e.injective ?_
    rw [map_smul, StateSpace.equiv_degreeMap he (hshift _) (fun W => ?_) x,
      h _ _ f (S'.isDegreeCylinder_degreeCylinder _) hf, degreeFactor_neg σ k φ]
    exact isStateSpaceMap_apply_vector_of_isDegreeCylinder
      (S'.isDegreeCylinder_degreeCylinder _) hf W

omit [NeZero r] in
/-- The part of a multidegree of the graded space of the other part of the library, the degree passed as an
integer. -/
theorem gradedMultidegreePart_eq_map_lof (k' : Fin S'.numComponents → ℤ) {m : ℤ}
    (hm : ∑ i, k' i = m) :
    Canon.gradedMultidegreePart P S' k' =
      Submodule.map (DirectSum.lof ℂ ℤ _ m)
        (Canon.multidegreePart P
          (S'.disjointUnion (Canon.DecoratedSurface.gradingSphere r (-m)))
          (Fin.append k' fun _ => -m)) := by
  subst hm
  rfl

/-- The multidegree of the sum with the sphere, negated, is that of the other part of the library. -/
theorem append_neg_eq_neg_sphereMultidegree {n n' : ℕ} (hn : n' = n) (k : Fin n → ℤ) (m : ℤ)
    (i : Fin (n' + 1)) :
    (Fin.append (fun j => -k (Fin.cast hn j)) fun _ : Fin 1 => - -m) i =
      -sphereMultidegree k m (Fin.cast (congrArg (· + 1) hn) i) := by
  subst hn
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [sphereMultidegree]

/-- **The parts of the multidegrees of the graded spaces in the two parts of the library.**  In the degree
`m`, an isomorphism of `V(S ⊔ Ŝ₋ₘ)` with the part of degree `-m` of the other part of the library that keeps
the numbers of the components takes the part of the multidegree `k` to that of `-k`. -/
theorem map_gradedMultidegreePart_eq {k : Fin S.numComponentsB → ℤ} {m m' : ℤ} (hm' : m' = -m)
    {e : StateSpace r (S.sum (sphere r (-m))) ≃ₗ[ℂ] Canon.decoratedStateSpace P
      (S'.disjointUnion (Canon.DecoratedSurface.gradingSphere r (-m')))}
    {Φ : Filling (S.sum (sphere r (-m))) → Canon.DecoratedCobordism
      (Canon.DecoratedSurface.empty r)
      (S'.disjointUnion (Canon.DecoratedSurface.gradingSphere r (-m')))}
    (he : ∀ (E : DecoratedSurface r) (hE : IsEmpty E.surface.carrier)
      (M : DecoratedCobordism E (S.sum (sphere r (-m)))),
      e (StateSpace.of M) = Canon.universalSpace.vector (P _) (Φ ⟨⟨E, hE⟩, M⟩))
    (hn : S'.numComponents = S.numComponentsB)
    (hshift : ∀ φ M, Canon.universalSpace.vector (P _) (Φ (M.degreeShift φ)) =
      Canon.universalSpace.vector (P _)
        ((Φ M).degreeShift fun i => -φ (Fin.cast (congrArg (· + 1) hn) i)))
    (hmap : ∀ ϕ, ∃ f, Canon.IsStateSpaceMap P
      ((S'.disjointUnion (Canon.DecoratedSurface.gradingSphere r (-m'))).degreeCylinder ϕ) f)
    (hm : ∑ i, k i = m) :
    (gradedMultidegreePart S k m hm).map
        ((DirectSum.lof ℂ ℤ _ m').comp e.toLinearMap) =
      Canon.gradedMultidegreePart P S' fun i => -k (Fin.cast hn i) := by
  subst hm'
  rw [gradedMultidegreePart_eq_map_lof (m := -m), Submodule.map_comp]
  · exact congrArg (Submodule.map _) (map_multidegreePart_eq he
      (finCongr (congrArg (· + 1) hn)) hshift hmap
      (fun i => append_neg_eq_neg_sphereMultidegree hn k m i))
  · rw [Finset.sum_neg_distrib, ← hm]
    exact congrArg Neg.neg (Equiv.sum_comp (finCongr hn) k)

end CGP

end
