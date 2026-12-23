/-
The homology of the reduced Khovanov complex of a height, summed over the degrees.
-/
import Canon.Khovanov.Reduced
import Canon.Khovanov.ReducedComplex
import Canon.Lemmas.Khovanov.Incidence

/-!
# The reduced Khovanov homology of a height

The differential of the reduced complex of heights is a direct sum over the degrees, so its
homology in a height is the direct sum over the degrees of the reduced Khovanov homology.  This
identifies the second page of a spectral sequence whose first page is the reduced Khovanov
complex.

* `FloerAnalysis.KhovanovPage.nonempty_homology_lmap_equiv`: the homology of a direct sum of maps.
* `FloerAnalysis.KhovanovPage.nonempty_homology_equiv_reducedHomology`: the homology in a height.
* `FloerAnalysis.KhovanovPage.coefficientsEquiv`, `coefficients_reducedChainDifferential`: the
  chains of a height by their coefficients at the states, and the differential in them.
* `FloerAnalysis.KhovanovPage.finite_reducedChains`: the chains of a height are finitely generated.
-/

namespace FloerAnalysis.KhovanovPage

open DirectSum KhovanovB Diagram

section Sum

variable {R : Type*} [Ring R] {ι : Type*} {A B C : ι → Type*}
  [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]
  [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)]

/-- The homology of direct sums of maps is the direct sum of the homologies. -/
theorem nonempty_homology_lmap_equiv {H : ι → Type*} [∀ i, AddCommGroup (H i)]
    [∀ i, Module R (H i)] (f : ∀ i, A i →ₗ[R] B i) (g : ∀ i, B i →ₗ[R] C i)
    (π : ∀ i, ↥(LinearMap.ker (g i)) →ₗ[R] H i) (hπ : ∀ i, Function.Surjective (π i))
    (hπker : ∀ i z, π i z = 0 ↔ (z : B i) ∈ LinearMap.range (f i)) :
    Nonempty ((↥(LinearMap.ker (lmap g)) ⧸
        (LinearMap.range (lmap f)).submoduleOf (LinearMap.ker (lmap g))) ≃ₗ[R] ⨁ i, H i) := by
  let S : (⨁ i, ↥(LinearMap.ker (g i))) →ₗ[R] ⨁ i, B i :=
    lmap fun i => (LinearMap.ker (g i)).subtype
  have hS : ∀ z, S z ∈ LinearMap.ker (lmap g) := fun z => by
    rw [ker_lmap]
    exact fun i _ => (z i).2
  let Φ := (Submodule.mkQ ((LinearMap.range (lmap f)).submoduleOf (LinearMap.ker (lmap g)))).comp
    (S.codRestrict _ hS)
  have hΦ : Function.Surjective Φ := fun y => by
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [ker_lmap] at hx
    obtain ⟨z, rfl⟩ : x ∈ LinearMap.range S := by
      rw [range_lmap]
      exact fun i hi => ⟨⟨x i, hx i hi⟩, rfl⟩
    exact ⟨z, rfl⟩
  let Q : (⨁ i, ↥(LinearMap.ker (g i))) →ₗ[R] ⨁ i, H i := lmap π
  have hQ : Function.Surjective Q := (lmap_surjective π).2 hπ
  have hker : LinearMap.ker Φ = LinearMap.ker Q := Submodule.ext fun z => by
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    change Submodule.Quotient.mk _ = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    change S z ∈ LinearMap.range (lmap f) ↔ _
    rw [range_lmap, DFinsupp.ext_iff]
    refine forall_congr' fun i => ?_
    rw [show (Q z) i = π i (z i) from rfl, DirectSum.zero_apply, hπker]
    simp only [Set.mem_univ, forall_true_left]
    rfl
  exact ⟨(Φ.quotKerEquivOfSurjective hΦ).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (Q.quotKerEquivOfSurjective hQ))⟩

end Sum

universe u

variable (R : Type u) [CommRing R] (D : PD) (p : D.Edge)

/-- The part of degree `j` of the differential from height `i` to height `i + 1`. -/
def partDifferential (i j : ℤ) :
    reducedChainsPart R D p i j →ₗ[R] reducedChainsPart R D p (i + 1) j :=
  Matrix.vecMulLinear (Matrix.of fun x y => (differentialCoeff D y.1 x.1 : R))

/-- The differential between two heights is the sum of its parts. -/
theorem reducedChainDifferential_eq (i : ℤ) :
    reducedChainDifferential R D p i = lmap (partDifferential R D p i) :=
  rfl

/-- A chain of height `i` and degree `j`, extended by zero to all the states. -/
def extend (i j : ℤ) : reducedChainsPart R D p i j →ₗ[R] (ReducedState D p → R) where
  toFun v x := if h : x.1.height = i ∧ x.1.qDegree = j then v ⟨x.1, x.2, h⟩ else 0
  map_add' v w := funext fun x => by
    simp only [Pi.add_apply]
    split_ifs with h
    · rfl
    · exact (add_zero 0).symm
  map_smul' c v := funext fun x => by
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs with h
    · rfl
    · exact (smul_zero c).symm

/-- The extension at a state of the height and degree. -/
theorem extend_apply {i j : ℤ} (v : reducedChainsPart R D p i j) (x : ReducedState D p)
    (h : x.1.height = i ∧ x.1.qDegree = j) : extend R D p i j v x = v ⟨x.1, x.2, h⟩ :=
  dif_pos h

/-- The extension vanishes at the other states. -/
theorem extend_apply_of_ne {i j : ℤ} (v : reducedChainsPart R D p i j) (x : ReducedState D p)
    (h : ¬ (x.1.height = i ∧ x.1.qDegree = j)) : extend R D p i j v x = 0 :=
  dif_neg h

/-- The extension by zero is injective. -/
theorem extend_injective (i j : ℤ) : Function.Injective (extend R D p i j) := fun v w hvw =>
  funext fun ⟨x, hm, h⟩ => by
    simpa only [extend_apply R D p _ ⟨x, hm⟩ h] using congrFun hvw ⟨x, hm⟩

/-- The extensions are the chains of height `i` and degree `j - 1` of the reduced complex. -/
theorem range_extend (i j : ℤ) :
    LinearMap.range (extend R D p i j) = reducedPiece R D p i (j - 1) := by
  refine Submodule.ext fun f => ⟨?_, fun hf => ?_⟩
  · rintro ⟨v, rfl⟩ x hx
    by_contra hne
    exact hx (extend_apply_of_ne R D p v x fun h => hne ⟨h.1, by rw [h.2]⟩)
  · let v : reducedChainsPart R D p i j := fun z => f (⟨z.1, z.2.1⟩ : ReducedState D p)
    refine ⟨v, funext fun x => ?_⟩
    by_cases h : x.1.height = i ∧ x.1.qDegree = j
    · exact extend_apply R D p v x h
    · refine (extend_apply_of_ne R D p v x h).trans ?_
      by_contra h0
      obtain ⟨h1, h2⟩ := hf x (Ne.symm h0)
      exact h ⟨h1, by omega⟩

/-- A chain of height `i` by its coefficient at every state of that height: at a state, the value
there of the part of the chain of the degree of the state. -/
def coefficients (i : ℤ) :
    reducedChains R D p i →ₗ[R] ({x : ReducedState D p // x.1.height = i} → R) :=
  LinearMap.pi fun x => LinearMap.proj (φ := fun _ : {z : EnhancedState D //
      z.label (D.circleOf z.state p) = false ∧ z.height = i ∧ z.qDegree = x.1.1.qDegree} => R)
      ⟨x.1.1, x.1.2, x.2, rfl⟩ ∘ₗ
    DirectSum.component R ℤ (reducedChainsPart R D p i) x.1.1.qDegree

/-- A chain of a height is the same as its coefficients. -/
theorem coefficients_bijective (i : ℤ) : Function.Bijective (coefficients R D p i) := by
  classical
  refine ⟨fun v w hvw => DirectSum.ext_component R fun j => funext fun z => ?_, fun f => ?_⟩
  · obtain ⟨z, hm, hz, rfl⟩ := z
    exact congrFun hvw ⟨⟨z, hm⟩, hz⟩
  · let S := Finset.univ.image fun x : ReducedState D p => x.1.qDegree
    refine ⟨DirectSum.mk (reducedChainsPart R D p i) S fun _ z => f ⟨⟨z.1, z.2.1⟩, z.2.2.1⟩,
      funext fun x => ?_⟩
    have hx : x.1.1.qDegree ∈ S :=
      Finset.mem_image_of_mem (fun x : ReducedState D p => x.1.qDegree) (Finset.mem_univ x.1)
    change DirectSum.mk (reducedChainsPart R D p i) S
      (fun _ z => f ⟨⟨z.1, z.2.1⟩, z.2.2.1⟩) x.1.1.qDegree _ = f x
    erw [DirectSum.mk_apply_of_mem hx]
    rfl

/-- The coefficients as an isomorphism. -/
noncomputable def coefficientsEquiv (i : ℤ) :
    reducedChains R D p i ≃ₗ[R] ({x : ReducedState D p // x.1.height = i} → R) :=
  LinearEquiv.ofBijective _ (coefficients_bijective R D p i)

/-- The chains of a height are finitely generated: there are finitely many enhanced states. -/
theorem finite_reducedChains (i : ℤ) : Module.Finite R (reducedChains R D p i) :=
  Module.Finite.equiv (coefficientsEquiv R D p i).symm

/-- The differential between two heights on coefficients: the incidence numbers. -/
theorem coefficients_reducedChainDifferential (i : ℤ) (f : reducedChains R D p i)
    (y : {y : ReducedState D p // y.1.height = i + 1}) :
    coefficients R D p (i + 1) (reducedChainDifferential R D p i f) y =
      ∑ x : {x : ReducedState D p // x.1.height = i},
        coefficients R D p i f x * (reducedIncidence D p x.1 y.1 : R) := by
  refine Fintype.sum_of_injective
    (fun z : {z : EnhancedState D //
        z.label (D.circleOf z.state p) = false ∧ z.height = i ∧ z.qDegree = y.1.1.qDegree} =>
      (⟨⟨z.1, z.2.1⟩, z.2.2.1⟩ : {x : ReducedState D p // x.1.height = i}))
    (fun a b hab => Subtype.ext (congrArg (fun s : {x : ReducedState D p // x.1.height = i} =>
      s.1.1) hab))
    (fun z => (DirectSum.component R ℤ (reducedChainsPart R D p i) y.1.1.qDegree f) z *
      (differentialCoeff D y.1.1 z.1 : R)) _ (fun x hx => ?_)
    fun z => ?_
  · refine mul_eq_zero_of_right _ ?_
    by_contra hne
    have h0 : incidence D x.1.1 y.1.1 ≠ 0 := fun h0 =>
      hne (show ((incidence D x.1.1 y.1.1 : ℤ) : R) = 0 by rw [h0, Int.cast_zero])
    exact hx ⟨⟨x.1.1, x.1.2, x.2, (incidence_ne_zero D.isPlanar h0).2.symm⟩, rfl⟩
  · obtain ⟨z, hm, hz, hq⟩ := z
    change (DirectSum.component R ℤ (reducedChainsPart R D p i) y.1.1.qDegree f)
        ⟨z, hm, hz, hq⟩ * _ =
      (DirectSum.component R ℤ (reducedChainsPart R D p i) z.qDegree f) ⟨z, hm, hz, rfl⟩ * _
    congr 1
    revert hq
    generalize y.1.1.qDegree = j
    rintro rfl
    rfl

/-- The differential of all heights carries the extension of a chain to that of its image. -/
theorem reducedDifferential_comp_extend (i j : ℤ) :
    reducedDifferential R D p ∘ₗ extend R D p i j =
      extend R D p (i + 1) j ∘ₗ partDifferential R D p i j := by
  refine LinearMap.ext fun v => funext fun y => ?_
  change ∑ x, extend R D p i j v x * (differentialCoeff D y.1 x.1 : R) =
    extend R D p (i + 1) j (partDifferential R D p i j v) y
  by_cases hy : y.1.height = i + 1 ∧ y.1.qDegree = j
  · rw [extend_apply R D p _ y hy]
    refine (Fintype.sum_of_injective
      (fun x : {x : EnhancedState D //
        x.label (D.circleOf x.state p) = false ∧ x.height = i ∧ x.qDegree = j} =>
          (⟨x.1, x.2.1⟩ : ReducedState D p))
      (fun a b hab => Subtype.ext (congrArg (fun s : ReducedState D p => s.1) hab))
      (fun x => v x * (differentialCoeff D y.1 x.1 : R)) _ (fun x hx => ?_) fun x => ?_).symm
    · rw [extend_apply_of_ne R D p v x fun h => hx ⟨⟨x.1, x.2, h⟩, rfl⟩, zero_mul]
    · rw [extend_apply R D p v ⟨x.1, x.2.1⟩ x.2.2]
  · rw [extend_apply_of_ne R D p _ y hy]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x.1.height = i ∧ x.1.qDegree = j
    · have h0 : differentialCoeff D y.1 x.1 = 0 := by
        by_contra hne
        obtain ⟨h1, h2⟩ := incidence_ne_zero D.isPlanar hne
        exact hy ⟨by rw [h1, hx.1], by rw [h2, hx.2]⟩
      rw [h0, Int.cast_zero, mul_zero]
    · rw [extend_apply_of_ne R D p v x hx, zero_mul]

/-- The homology of the part of degree `j` in height `h + 1` is a group of the reduced complex. -/
theorem nonempty_homology_part_equiv (h j : ℤ) :
    Nonempty ((↥(LinearMap.ker (partDifferential R D p (h + 1) j)) ⧸
        (LinearMap.range (partDifferential R D p h j)).submoduleOf
          (LinearMap.ker (partDifferential R D p (h + 1) j))) ≃ₗ[R]
      reducedBracketHomology R D p (h + 1) (j - 1)) := by
  set A := LinearMap.ker (partDifferential R D p (h + 1) j) with hA
  have hmap : A.map (extend R D p (h + 1) j) =
      LinearMap.ker (reducedDifferential R D p) ⊓ reducedPiece R D p (h + 1) (j - 1) := by
    rw [← range_extend]
    refine Submodule.ext fun f => ⟨?_, ?_⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨?_, v, rfl⟩
      change reducedDifferential R D p (extend R D p (h + 1) j v) = 0
      rw [← LinearMap.comp_apply, reducedDifferential_comp_extend, LinearMap.comp_apply,
        LinearMap.mem_ker.1 hv, map_zero]
    · rintro ⟨hf, v, rfl⟩
      refine ⟨v, extend_injective R D p (h + 1 + 1) j ?_, rfl⟩
      rw [map_zero, ← LinearMap.comp_apply, ← reducedDifferential_comp_extend]
      exact hf
  let e : ↥A ≃ₗ[R]
      ↥(LinearMap.ker (reducedDifferential R D p) ⊓ reducedPiece R D p (h + 1) (j - 1)) :=
    (Submodule.equivMapOfInjective _ (extend_injective R D p (h + 1) j) A).trans
      (LinearEquiv.ofEq _ _ hmap)
  have hrange : (reducedPiece R D p (h + 1 - 1) (j - 1)).map (reducedDifferential R D p) =
      (LinearMap.range (partDifferential R D p h j)).map (extend R D p (h + 1) j) := by
    rw [add_sub_cancel_right, ← range_extend R D p h j, ← LinearMap.range_comp,
      reducedDifferential_comp_extend, LinearMap.range_comp]
  refine ⟨Submodule.Quotient.equiv _ (((reducedPiece R D p (h + 1 - 1) (j - 1)).map
    (reducedDifferential R D p)).comap (LinearMap.ker (reducedDifferential R D p) ⊓
      reducedPiece R D p (h + 1) (j - 1)).subtype) e ?_⟩
  refine Submodule.ext fun g => ?_
  rw [Submodule.mem_comap, hrange]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.1, ha, rfl⟩
  · rintro ⟨b, hb, hbg⟩
    obtain ⟨a, rfl⟩ := e.surjective g
    obtain rfl : b = a.1 := extend_injective R D p (h + 1) j hbg
    exact ⟨a, hb, rfl⟩

/-- **The homology of the reduced complex in a height** is the sum over the degrees of the
reduced Khovanov homology of the shifted homological degree. -/
theorem nonempty_homology_equiv_reducedHomology (o : D.Orientation) (h : ℤ) :
    Nonempty ((↥(LinearMap.ker (reducedChainDifferential R D p (h + 1))) ⧸
        (LinearMap.range (reducedChainDifferential R D p h)).submoduleOf
          (LinearMap.ker (reducedChainDifferential R D p (h + 1)))) ≃ₗ[R]
      ⨁ j : ℤ, reducedHomology R D o p
        (h + 1 - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card) j) := by
  set m : ℤ := ↑(Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card with hm
  set q : ℤ := ↑(Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card with hq
  obtain ⟨e⟩ := nonempty_homology_lmap_equiv
    (partDifferential R D p h) (partDifferential R D p (h + 1))
    (H := fun j => ↥(LinearMap.ker (partDifferential R D p (h + 1) j)) ⧸
      (LinearMap.range (partDifferential R D p h j)).submoduleOf
        (LinearMap.ker (partDifferential R D p (h + 1) j)))
    (fun _ => Submodule.mkQ _) (fun _ => Submodule.mkQ_surjective _)
    fun _ _ => Submodule.Quotient.mk_eq_zero _
  have hpart : ∀ j : ℤ, Nonempty ((↥(LinearMap.ker (partDifferential R D p (h + 1) j)) ⧸
        (LinearMap.range (partDifferential R D p h j)).submoduleOf
          (LinearMap.ker (partDifferential R D p (h + 1) j))) ≃ₗ[R]
      reducedHomology R D o p (h + 1 - m) (j + (q - 2 * m - 1))) := fun j => by
    change Nonempty (_ ≃ₗ[R] reducedBracketHomology R D p (h + 1 - m + m)
      (j + (q - 2 * m - 1) - q + 2 * m))
    rw [sub_add_cancel, show j + (q - 2 * m - 1) - q + 2 * m = j - 1 by ring]
    exact nonempty_homology_part_equiv R D p h j
  let E := fun j => (hpart j).some
  rw [reducedChainDifferential_eq, reducedChainDifferential_eq]
  exact ⟨e.trans ((congrLinearEquiv E).trans ((lequivCongrLeft R
    (M := fun j => reducedHomology R D o p (h + 1 - m) (j + (q - 2 * m - 1)))
    (Equiv.addRight (q - 2 * m - 1))).trans (congrLinearEquiv fun k =>
      LinearEquiv.cast (R := R) (M := fun j => reducedHomology R D o p (h + 1 - m) j)
        ((Equiv.addRight (q - 2 * m - 1)).apply_symm_apply k))))⟩

end FloerAnalysis.KhovanovPage
