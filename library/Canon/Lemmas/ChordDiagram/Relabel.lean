/-
Renumbering the circles of chord diagrams.
-/
import Canon.Lemmas.ChordDiagram.Functional
import Canon.Lemmas.ChordDiagram.Product

/-!
# Renumbering the circles of chord diagrams

A permutation `σ` of the numbers of the circles acts on the chord diagrams on `k` circles: the
circle with the number `c` gets the number `σ c`, and the chords stay where they are. On Gauss
codes the word of the circle `σ c` of the new code is the word of the circle `c` of the old one.
This is the map of chord diagrams given by a homeomorphism of the union of the circles that
keeps the orientations and permutes the circles. It sends four-term combinations to four-term
combinations and diagrams with an isolated chord to diagrams with an isolated chord, hence it
induces linear automorphisms of the space of chord diagrams and of the space of unframed chord
diagrams, which keep the degrees.

## Main definitions and results

* `ChordDiagram.OnCircles.reindex σ D`: the diagram `D` with its circles renumbered by `σ`, with
  its value on Gauss codes `ChordDiagram.OnCircles.reindex_mk`.
* `ChordDiagram.Space.reindex R σ`, `ChordDiagram.ReducedSpace.reindex R σ`: the induced linear
  automorphisms, with their values on the classes of diagrams (`reindex_of`, `reindex_of_mk`).
* `reindex_one`, `reindex_mul`: the identity permutation gives the identity, and a product of
  permutations gives the composite.
* `ChordDiagram.Space.map_degree_reindex`, `ChordDiagram.ReducedSpace.map_degree_reindex`: each
  homogeneous part is mapped onto itself.
* `ChordDiagram.Space.reindex_swap_ne`, `ChordDiagram.ReducedSpace.reindex_swap_ne`: exchanging
  two circles is not the identity.
-/

noncomputable section

namespace ChordDiagram

open Finsupp

variable {k : ℕ}

/-! ### Gauss codes -/

/-- Renumbering the words of a Gauss code gives a Gauss code. -/
theorem IsCode.reindex {w : Fin k → List ℕ} (hw : IsCode w) (σ : Equiv.Perm (Fin k)) :
    IsCode fun c => w (σ.symm c) := by
  intro c a ha
  rw [Equiv.sum_comp σ.symm fun c' => (w c').count a]
  exact hw (σ.symm c) a ha

/-- Renumbering the words of a family does not change the letters that occur in it. -/
theorem mem_flat_reindex {w : Fin k → List ℕ} (σ : Equiv.Perm (Fin k)) {a : ℕ} :
    a ∈ flat (fun c => w (σ.symm c)) ↔ a ∈ flat w := by
  rw [mem_flat, mem_flat]
  exact ⟨fun ⟨c, hc⟩ => ⟨σ.symm c, hc⟩, fun ⟨c, hc⟩ => ⟨σ c, by rwa [Equiv.symm_apply_apply]⟩⟩

/-- Renumbering the words commutes with putting a letter into a word: the letter goes into the
word with the new number. -/
theorem insertAt_reindex (w : Fin k → List ℕ) (σ : Equiv.Perm (Fin k)) (c : Fin k) (i b : ℕ) :
    (fun c' => insertAt w c i b (σ.symm c')) = insertAt (fun c' => w (σ.symm c')) (σ c) i b := by
  funext c'
  unfold insertAt
  by_cases hc : c' = σ c
  · subst hc
    simp
  · have hc' : σ.symm c' ≠ c := fun h => hc (by rw [← h, Equiv.apply_symm_apply])
    rw [Function.update_of_ne hc, Function.update_of_ne hc']

/-! ### Diagrams -/

/-- The chord diagram `D` with its circles renumbered by the permutation `σ`: the circle with the
number `c` gets the number `σ c`. In terms of Gauss codes, the word of the circle `σ c` of the
new diagram is the word of the circle `c` of `D` (`ChordDiagram.OnCircles.reindex_mk`). -/
def OnCircles.reindex (σ : Equiv.Perm (Fin k)) (D : OnCircles k) : OnCircles k :=
  OnCircles.mk (fun c => Classical.choose D.2 (σ.symm c))
    ((Classical.choose_spec D.2).1.reindex σ)

/-- Renumbering the circles of the diagram of a Gauss code renumbers the words of the code. -/
theorem OnCircles.reindex_mk (σ : Equiv.Perm (Fin k)) {w : Fin k → List ℕ} (hw : IsCode w) :
    (OnCircles.mk w hw).reindex σ = OnCircles.mk (fun c => w (σ.symm c)) (hw.reindex σ) := by
  unfold OnCircles.reindex
  have hspec := Classical.choose_spec (OnCircles.mk w hw).2
  have h1 : OnCircles.mk _ hspec.1 = OnCircles.mk w hw := Subtype.ext hspec.2
  obtain ⟨r, g, hg, h⟩ := (OnCircles.mk_eq_mk_iff hw hspec.1).mp h1
  refine (OnCircles.mk_eq_mk_iff (hw.reindex σ) _).mpr
    ⟨fun c => r (σ.symm c), g, fun a ha b hb => ?_, fun c => h (σ.symm c)⟩
  exact hg a ((mem_flat_reindex σ).mp ha) b ((mem_flat_reindex σ).mp hb)

/-- The identity permutation does not change a diagram. -/
@[simp]
theorem OnCircles.reindex_one (D : OnCircles k) : D.reindex 1 = D := by
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [OnCircles.reindex_mk]
  rfl

/-- Renumbering by a product of permutations is renumbering by the second and then by the
first. -/
theorem OnCircles.reindex_mul (σ τ : Equiv.Perm (Fin k)) (D : OnCircles k) :
    D.reindex (σ * τ) = (D.reindex τ).reindex σ := by
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [OnCircles.reindex_mk, OnCircles.reindex_mk, OnCircles.reindex_mk]
  rfl

/-- Renumbering by a permutation and then by its inverse gives the diagram back. -/
@[simp]
theorem OnCircles.reindex_inv_reindex (σ : Equiv.Perm (Fin k)) (D : OnCircles k) :
    (D.reindex σ).reindex σ⁻¹ = D := by
  rw [← OnCircles.reindex_mul, inv_mul_cancel, OnCircles.reindex_one]

/-- Renumbering by the inverse of a permutation and then by the permutation gives the diagram
back. -/
@[simp]
theorem OnCircles.reindex_reindex_inv (σ : Equiv.Perm (Fin k)) (D : OnCircles k) :
    (D.reindex σ⁻¹).reindex σ = D := by
  rw [← OnCircles.reindex_mul, mul_inv_cancel, OnCircles.reindex_one]

/-- Renumbering the circles is a bijection of the set of chord diagrams. -/
theorem OnCircles.reindex_bijective (σ : Equiv.Perm (Fin k)) :
    Function.Bijective (OnCircles.reindex σ) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨OnCircles.reindex σ⁻¹, OnCircles.reindex_inv_reindex σ, OnCircles.reindex_reindex_inv σ⟩

/-- Renumbering the circles does not change the number of chords. -/
@[simp]
theorem OnCircles.order_reindex (σ : Equiv.Perm (Fin k)) (D : OnCircles k) :
    (D.reindex σ).order = D.order := by
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  rw [OnCircles.reindex_mk, OnCircles.order_mk, OnCircles.order_mk,
    Equiv.sum_comp σ.symm fun c => (w c).length]

/-- A diagram with an isolated chord still has one after its circles are renumbered. -/
theorem OnCircles.HasIsolatedChord.reindex {D : OnCircles k} (h : D.HasIsolatedChord)
    (σ : Equiv.Perm (Fin k)) : (D.reindex σ).HasIsolatedChord := by
  obtain ⟨S, hS, c, a, s, v, hshape, hs⟩ := OnCircles.hasIsolatedChord_iff_exists.mp h
  obtain ⟨hSc, rfl⟩ := OnCircles.exists_mk_of_mem hS
  rw [OnCircles.reindex_mk]
  refine OnCircles.hasIsolatedChord_mk (c := σ c) (a := a) (v := v) _ ?_ hs
  rw [Equiv.symm_apply_apply]
  exact hshape

/-- Renumbering the circles does not change whether a diagram has an isolated chord. -/
@[simp]
theorem OnCircles.hasIsolatedChord_reindex (σ : Equiv.Perm (Fin k)) (D : OnCircles k) :
    (D.reindex σ).HasIsolatedChord ↔ D.HasIsolatedChord :=
  ⟨fun h => by simpa using h.reindex σ⁻¹, fun h => h.reindex σ⟩

/-- Renumbering the circles of a diagram obtained by putting a letter into a Gauss code: the
letter is put, at the same place, into the word with the new number of the renumbered code. -/
theorem OnCircles.reindex_mk_insertAt (σ : Equiv.Perm (Fin k)) {w : Fin k → List ℕ} {c : Fin k}
    {i b : ℕ} (h : IsCode (insertAt w c i b)) :
    ∃ h' : IsCode (insertAt (fun c' => w (σ.symm c')) (σ c) i b),
      (OnCircles.mk _ h).reindex σ = OnCircles.mk _ h' := by
  have e := insertAt_reindex w σ c i b
  refine ⟨e ▸ h.reindex σ, ?_⟩
  rw [OnCircles.reindex_mk]
  exact Subtype.ext (congrArg codes e)

/-! ### The space of chord diagrams -/

variable (R : Type*) [CommRing R]

/-- Renumbering the circles sends the four-term combinations to four-term combinations: the
alternating sum of the classes of the four renumbered diagrams of a four-term combination is
zero in the space of chord diagrams. -/
theorem Space.fourTerm_le_ker_lift_reindex (σ : Equiv.Perm (Fin k)) :
    fourTerm R k ≤ LinearMap.ker
      (Finsupp.lift (Space R k) R (OnCircles k) fun D => Space.of R (D.reindex σ)) := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  simp only [map_sub, map_add, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul,
    one_smul]
  obtain ⟨h₁', e₁⟩ := OnCircles.reindex_mk_insertAt σ h₁
  obtain ⟨h₂', e₂⟩ := OnCircles.reindex_mk_insertAt σ h₂
  obtain ⟨h₃', e₃⟩ := OnCircles.reindex_mk_insertAt σ h₃
  obtain ⟨h₄', e₄⟩ := OnCircles.reindex_mk_insertAt σ h₄
  rw [e₁, e₂, e₃, e₄]
  refine Space.of_sub_of_add_of_sub_of R (fun c => w (σ.symm c)) a b (σ c₁) (σ c₂) i₁ i₂
    h₁' h₂' h₃' h₄' ?_ ?_ fun h => hne ?_
  · rwa [Equiv.symm_apply_apply]
  · rwa [Equiv.symm_apply_apply]
  · rw [Prod.mk.injEq] at h ⊢
    exact ⟨σ.injective h.1, h.2⟩

/-- The linear map of the space of chord diagrams that renumbers the circles of every diagram by
the permutation `σ`. -/
def Space.reindexHom (σ : Equiv.Perm (Fin k)) : Space R k →ₗ[R] Space R k :=
  (fourTerm R k).liftQ _ (Space.fourTerm_le_ker_lift_reindex R σ)

/-- The renumbering map sends the class of a diagram to the class of the renumbered diagram. -/
theorem Space.reindexHom_of (σ : Equiv.Perm (Fin k)) (D : OnCircles k) :
    Space.reindexHom R σ (Space.of R D) = Space.of R (D.reindex σ) := by
  have h : Space.reindexHom R σ (Space.of R D)
      = Finsupp.lift (Space R k) R (OnCircles k) (fun D => Space.of R (D.reindex σ))
        (single D 1) := rfl
  rw [h, Finsupp.lift_apply, Finsupp.sum_single_index (by rw [zero_smul]), one_smul]

/-- The linear automorphism of the space of chord diagrams on `k` circles that renumbers the
circles by the permutation `σ`: it sends the class of a diagram to the class of the diagram in
which the circle with the number `c` has got the number `σ c`. This is the isomorphism induced
by a homeomorphism of the union of the circles that keeps the orientations and permutes the
circles as `σ` does. -/
def Space.reindex (σ : Equiv.Perm (Fin k)) : Space R k ≃ₗ[R] Space R k :=
  LinearEquiv.ofLinearMap (Space.reindexHom R σ) (Space.reindexHom R σ⁻¹)
    (Space.hom_ext fun D => by
      rw [LinearMap.comp_apply, Space.reindexHom_of, Space.reindexHom_of,
        OnCircles.reindex_reindex_inv, LinearMap.id_apply])
    (Space.hom_ext fun D => by
      rw [LinearMap.comp_apply, Space.reindexHom_of, Space.reindexHom_of,
        OnCircles.reindex_inv_reindex, LinearMap.id_apply])

/-- Renumbering the circles sends the class of a diagram to the class of the renumbered
diagram. -/
@[simp]
theorem Space.reindex_of (σ : Equiv.Perm (Fin k)) (D : OnCircles k) :
    Space.reindex R σ (Space.of R D) = Space.of R (D.reindex σ) :=
  Space.reindexHom_of R σ D

/-- Renumbering the circles sends the class of the diagram of a Gauss code to the class of the
diagram of the code with its words renumbered. -/
theorem Space.reindex_of_mk (σ : Equiv.Perm (Fin k)) {w : Fin k → List ℕ} (hw : IsCode w) :
    Space.reindex R σ (Space.of R (OnCircles.mk w hw))
      = Space.of R (OnCircles.mk (fun c => w (σ.symm c)) (hw.reindex σ)) := by
  rw [Space.reindex_of, OnCircles.reindex_mk]

/-- The identity permutation gives the identity of the space of chord diagrams. -/
@[simp]
theorem Space.reindex_one : Space.reindex R (1 : Equiv.Perm (Fin k)) = LinearEquiv.refl R _ :=
  LinearEquiv.toLinearMap_injective <| Space.hom_ext fun D => by
    rw [LinearEquiv.coe_coe, Space.reindex_of, OnCircles.reindex_one]
    rfl

/-- A product of permutations gives the composite of the renumbering maps: first the second
permutation, then the first. -/
theorem Space.reindex_mul (σ τ : Equiv.Perm (Fin k)) :
    Space.reindex R (σ * τ) = (Space.reindex R τ).trans (Space.reindex R σ) :=
  LinearEquiv.toLinearMap_injective <| Space.hom_ext fun D => by
    rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.trans_apply, Space.reindex_of,
      Space.reindex_of, Space.reindex_of, OnCircles.reindex_mul]

/-- Renumbering by a product of permutations, applied to an element. -/
theorem Space.reindex_mul_apply (σ τ : Equiv.Perm (Fin k)) (x : Space R k) :
    Space.reindex R (σ * τ) x = Space.reindex R σ (Space.reindex R τ x) := by
  rw [Space.reindex_mul, LinearEquiv.trans_apply]

/-- The inverse of the renumbering by `σ` is the renumbering by the inverse of `σ`. -/
theorem Space.reindex_symm (σ : Equiv.Perm (Fin k)) :
    (Space.reindex R σ).symm = Space.reindex R σ⁻¹ :=
  rfl

/-- Renumbering the circles maps each homogeneous part of the space of chord diagrams into
itself. -/
theorem Space.reindex_mem_degree (σ : Equiv.Perm (Fin k)) {n : ℕ} {x : Space R k}
    (hx : x ∈ Space.degree R k n) : Space.reindex R σ x ∈ Space.degree R k n := by
  have h : Space.degree R k n
      ≤ (Space.degree R k n).comap (Space.reindex R σ).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    have hD' : D.order = n := hD
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe, Space.reindex_of,
      ← hD', ← OnCircles.order_reindex σ D]
    exact Space.of_mem_degree R _
  exact h hx

/-- Renumbering the circles maps each homogeneous part of the space of chord diagrams onto
itself. -/
theorem Space.map_degree_reindex (σ : Equiv.Perm (Fin k)) (n : ℕ) :
    (Space.degree R k n).map (Space.reindex R σ).toLinearMap = Space.degree R k n := by
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact Space.reindex_mem_degree R σ hx
  · refine ⟨Space.reindex R σ⁻¹ x, Space.reindex_mem_degree R σ⁻¹ hx, ?_⟩
    rw [LinearEquiv.coe_coe, ← Space.reindex_mul_apply, mul_inv_cancel, Space.reindex_one]
    rfl

/-- An element of the space of chord diagrams is homogeneous of degree `n` exactly when its image
under a renumbering of the circles is. -/
theorem Space.reindex_mem_degree_iff (σ : Equiv.Perm (Fin k)) {n : ℕ} {x : Space R k} :
    Space.reindex R σ x ∈ Space.degree R k n ↔ x ∈ Space.degree R k n := by
  refine ⟨fun h => ?_, Space.reindex_mem_degree R σ⟩
  have h1 := Space.reindex_mem_degree R σ⁻¹ h
  rwa [← Space.reindex_mul_apply, inv_mul_cancel, Space.reindex_one] at h1

/-- Exchanging the two circles sends the class of the diagram with one chord on the first of two
circles to the class of the diagram with one chord on the second. -/
theorem Space.reindex_swap_of (h : IsCode ![[0, 0], []]) (h' : IsCode ![[], [0, 0]]) :
    Space.reindex R (Equiv.swap (0 : Fin 2) 1) (Space.of R (OnCircles.mk ![[0, 0], []] h))
      = Space.of R (OnCircles.mk ![[], [0, 0]] h') := by
  rw [Space.reindex_of_mk]
  congr 2
  funext c
  fin_cases c <;> rfl

/-- Over a nontrivial ring, the classes of the diagram with one chord on the first of two circles
and of the diagram with one chord on the second are different: the number of feet on the first
circle tells them apart. -/
theorem Space.of_first_ne_of_second [Nontrivial R] (h : IsCode ![[0, 0], []])
    (h' : IsCode ![[], [0, 0]]) :
    Space.of R (OnCircles.mk ![[], [0, 0]] h') ≠ Space.of R (OnCircles.mk ![[0, 0], []] h) := by
  obtain ⟨ε, hε⟩ := Space.exists_linearMap_of_feet R (k := 2)
    fun f => if f 0 = 2 then (1 : R) else 0
  intro he
  have h1 := congrArg ε he
  rw [hε, hε] at h1
  simp at h1

/-- Over a nontrivial ring, exchanging the two circles is not the identity of the space of chord
diagrams on two circles: it moves the class of the diagram with one chord on the first circle. -/
theorem Space.reindex_swap_ne [Nontrivial R] (h : IsCode ![[0, 0], []]) :
    Space.reindex R (Equiv.swap (0 : Fin 2) 1) (Space.of R (OnCircles.mk ![[0, 0], []] h))
      ≠ Space.of R (OnCircles.mk ![[0, 0], []] h) := by
  rw [Space.reindex_swap_of R h (by decide)]
  exact Space.of_first_ne_of_second R h _

/-! ### The space of unframed chord diagrams -/

/-- Renumbering the circles sends the four-term combinations and the diagrams with an isolated
chord to elements that are zero in the space of unframed chord diagrams. -/
theorem ReducedSpace.fourTerm_sup_oneTerm_le_ker_lift_reindex (σ : Equiv.Perm (Fin k)) :
    fourTerm R k ⊔ oneTerm R k ≤ LinearMap.ker
      (Finsupp.lift (ReducedSpace R k) R (OnCircles k)
        fun D => ReducedSpace.of R (D.reindex σ)) := by
  have hcomp : Finsupp.lift (ReducedSpace R k) R (OnCircles k)
        (fun D => ReducedSpace.of R (D.reindex σ))
      = (Space.toReduced R k).comp
        (Finsupp.lift (Space R k) R (OnCircles k) fun D => Space.of R (D.reindex σ)) := by
    refine Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
    simp [Space.toReduced_of]
  refine sup_le (fun x hx => ?_) (Submodule.span_le.mpr ?_)
  · rw [LinearMap.mem_ker, hcomp, LinearMap.comp_apply,
      LinearMap.mem_ker.mp (Space.fourTerm_le_ker_lift_reindex R σ hx), map_zero]
  · rintro x ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.lift_apply,
      Finsupp.sum_single_index (by rw [zero_smul]), one_smul]
    exact ReducedSpace.of_eq_zero_of_hasIsolatedChord R (hD.reindex σ)

/-- The linear map of the space of unframed chord diagrams that renumbers the circles of every
diagram by the permutation `σ`. -/
def ReducedSpace.reindexHom (σ : Equiv.Perm (Fin k)) : ReducedSpace R k →ₗ[R] ReducedSpace R k :=
  (fourTerm R k ⊔ oneTerm R k).liftQ _ (ReducedSpace.fourTerm_sup_oneTerm_le_ker_lift_reindex R σ)

/-- The renumbering map sends the class of a diagram to the class of the renumbered diagram. -/
theorem ReducedSpace.reindexHom_of (σ : Equiv.Perm (Fin k)) (D : OnCircles k) :
    ReducedSpace.reindexHom R σ (ReducedSpace.of R D) = ReducedSpace.of R (D.reindex σ) := by
  have h : ReducedSpace.reindexHom R σ (ReducedSpace.of R D)
      = Finsupp.lift (ReducedSpace R k) R (OnCircles k)
        (fun D => ReducedSpace.of R (D.reindex σ)) (single D 1) := rfl
  rw [h, Finsupp.lift_apply, Finsupp.sum_single_index (by rw [zero_smul]), one_smul]

/-- The linear automorphism of the space of unframed chord diagrams on `k` circles that renumbers
the circles by the permutation `σ`: it sends the class of a diagram to the class of the diagram
in which the circle with the number `c` has got the number `σ c`. -/
def ReducedSpace.reindex (σ : Equiv.Perm (Fin k)) : ReducedSpace R k ≃ₗ[R] ReducedSpace R k :=
  LinearEquiv.ofLinearMap (ReducedSpace.reindexHom R σ) (ReducedSpace.reindexHom R σ⁻¹)
    (ReducedSpace.hom_ext fun D => by
      rw [LinearMap.comp_apply, ReducedSpace.reindexHom_of, ReducedSpace.reindexHom_of,
        OnCircles.reindex_reindex_inv, LinearMap.id_apply])
    (ReducedSpace.hom_ext fun D => by
      rw [LinearMap.comp_apply, ReducedSpace.reindexHom_of, ReducedSpace.reindexHom_of,
        OnCircles.reindex_inv_reindex, LinearMap.id_apply])

/-- Renumbering the circles sends the class of a diagram to the class of the renumbered
diagram. -/
@[simp]
theorem ReducedSpace.reindex_of (σ : Equiv.Perm (Fin k)) (D : OnCircles k) :
    ReducedSpace.reindex R σ (ReducedSpace.of R D) = ReducedSpace.of R (D.reindex σ) :=
  ReducedSpace.reindexHom_of R σ D

/-- Renumbering the circles sends the class of the diagram of a Gauss code to the class of the
diagram of the code with its words renumbered. -/
theorem ReducedSpace.reindex_of_mk (σ : Equiv.Perm (Fin k)) {w : Fin k → List ℕ}
    (hw : IsCode w) :
    ReducedSpace.reindex R σ (ReducedSpace.of R (OnCircles.mk w hw))
      = ReducedSpace.of R (OnCircles.mk (fun c => w (σ.symm c)) (hw.reindex σ)) := by
  rw [ReducedSpace.reindex_of, OnCircles.reindex_mk]

/-- The projection onto the space of unframed chord diagrams commutes with renumbering the
circles. -/
theorem Space.toReduced_reindex (σ : Equiv.Perm (Fin k)) (x : Space R k) :
    Space.toReduced R k (Space.reindex R σ x)
      = ReducedSpace.reindex R σ (Space.toReduced R k x) := by
  have h : (Space.toReduced R k).comp (Space.reindex R σ).toLinearMap
      = (ReducedSpace.reindex R σ).toLinearMap.comp (Space.toReduced R k) :=
    Space.hom_ext fun D => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        Space.reindex_of, Space.toReduced_of, Space.toReduced_of, ReducedSpace.reindex_of]
  exact LinearMap.congr_fun h x

/-- The identity permutation gives the identity of the space of unframed chord diagrams. -/
@[simp]
theorem ReducedSpace.reindex_one :
    ReducedSpace.reindex R (1 : Equiv.Perm (Fin k)) = LinearEquiv.refl R _ :=
  LinearEquiv.toLinearMap_injective <| ReducedSpace.hom_ext fun D => by
    rw [LinearEquiv.coe_coe, ReducedSpace.reindex_of, OnCircles.reindex_one]
    rfl

/-- A product of permutations gives the composite of the renumbering maps: first the second
permutation, then the first. -/
theorem ReducedSpace.reindex_mul (σ τ : Equiv.Perm (Fin k)) :
    ReducedSpace.reindex R (σ * τ)
      = (ReducedSpace.reindex R τ).trans (ReducedSpace.reindex R σ) :=
  LinearEquiv.toLinearMap_injective <| ReducedSpace.hom_ext fun D => by
    rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      ReducedSpace.reindex_of, ReducedSpace.reindex_of, ReducedSpace.reindex_of,
      OnCircles.reindex_mul]

/-- Renumbering by a product of permutations, applied to an element. -/
theorem ReducedSpace.reindex_mul_apply (σ τ : Equiv.Perm (Fin k)) (x : ReducedSpace R k) :
    ReducedSpace.reindex R (σ * τ) x
      = ReducedSpace.reindex R σ (ReducedSpace.reindex R τ x) := by
  rw [ReducedSpace.reindex_mul, LinearEquiv.trans_apply]

/-- The inverse of the renumbering by `σ` is the renumbering by the inverse of `σ`. -/
theorem ReducedSpace.reindex_symm (σ : Equiv.Perm (Fin k)) :
    (ReducedSpace.reindex R σ).symm = ReducedSpace.reindex R σ⁻¹ :=
  rfl

/-- Renumbering the circles maps each homogeneous part of the space of unframed chord diagrams
into itself. -/
theorem ReducedSpace.reindex_mem_degree (σ : Equiv.Perm (Fin k)) {n : ℕ} {x : ReducedSpace R k}
    (hx : x ∈ ReducedSpace.degree R k n) :
    ReducedSpace.reindex R σ x ∈ ReducedSpace.degree R k n := by
  have h : ReducedSpace.degree R k n
      ≤ (ReducedSpace.degree R k n).comap (ReducedSpace.reindex R σ).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    have hD' : D.order = n := hD
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe, ReducedSpace.reindex_of,
      ← hD', ← OnCircles.order_reindex σ D]
    exact ReducedSpace.of_mem_degree R _
  exact h hx

/-- Renumbering the circles maps each homogeneous part of the space of unframed chord diagrams
onto itself. -/
theorem ReducedSpace.map_degree_reindex (σ : Equiv.Perm (Fin k)) (n : ℕ) :
    (ReducedSpace.degree R k n).map (ReducedSpace.reindex R σ).toLinearMap
      = ReducedSpace.degree R k n := by
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ReducedSpace.reindex_mem_degree R σ hx
  · refine ⟨ReducedSpace.reindex R σ⁻¹ x, ReducedSpace.reindex_mem_degree R σ⁻¹ hx, ?_⟩
    rw [LinearEquiv.coe_coe, ← ReducedSpace.reindex_mul_apply, mul_inv_cancel,
      ReducedSpace.reindex_one]
    rfl

/-- An element of the space of unframed chord diagrams is homogeneous of degree `n` exactly when
its image under a renumbering of the circles is. -/
theorem ReducedSpace.reindex_mem_degree_iff (σ : Equiv.Perm (Fin k)) {n : ℕ}
    {x : ReducedSpace R k} :
    ReducedSpace.reindex R σ x ∈ ReducedSpace.degree R k n ↔ x ∈ ReducedSpace.degree R k n := by
  refine ⟨fun h => ?_, ReducedSpace.reindex_mem_degree R σ⟩
  have h1 := ReducedSpace.reindex_mem_degree R σ⁻¹ h
  rwa [← ReducedSpace.reindex_mul_apply, inv_mul_cancel, ReducedSpace.reindex_one] at h1

/-- Exchanging the first two of three circles sends the class of the diagram in which the first
circle is joined by one chord to each of the other two to the class of the diagram in which the
second circle is joined by one chord to each of the other two. -/
theorem ReducedSpace.reindex_swap_of (h : IsCode ![[0, 1], [0], [1]])
    (h' : IsCode ![[0], [0, 1], [1]]) :
    ReducedSpace.reindex R (Equiv.swap (0 : Fin 3) 1)
        (ReducedSpace.of R (OnCircles.mk ![[0, 1], [0], [1]] h))
      = ReducedSpace.of R (OnCircles.mk ![[0], [0, 1], [1]] h') := by
  rw [ReducedSpace.reindex_of_mk]
  congr 2
  funext c
  fin_cases c <;> rfl

/-- Over a nontrivial ring, the classes in the space of unframed chord diagrams of the two
diagrams on three circles in which the first, respectively the second, circle is joined by one
chord to each of the other two are different: the number of feet on the first circle tells them
apart. -/
theorem ReducedSpace.of_first_ne_of_second [Nontrivial R] (h : IsCode ![[0, 1], [0], [1]])
    (h' : IsCode ![[0], [0, 1], [1]]) :
    ReducedSpace.of R (OnCircles.mk ![[0], [0, 1], [1]] h')
      ≠ ReducedSpace.of R (OnCircles.mk ![[0, 1], [0], [1]] h) := by
  obtain ⟨ε, hε⟩ := ReducedSpace.exists_linearMap_of_feet R (k := 3)
    fun f => if f 0 = 2 then (1 : R) else 0
  intro he
  have h1 := congrArg ε he
  rw [hε, hε, if_pos (by decide : ∀ c : Fin 3, (![[0], [0, 1], [1]] c).Nodup),
    if_pos (by decide : ∀ c : Fin 3, (![[0, 1], [0], [1]] c).Nodup)] at h1
  simp at h1

/-- Over a nontrivial ring, exchanging the first two of three circles is not the identity of the
space of unframed chord diagrams: it moves the class of the diagram in which the first circle is
joined by one chord to each of the other two. -/
theorem ReducedSpace.reindex_swap_ne [Nontrivial R] (h : IsCode ![[0, 1], [0], [1]]) :
    ReducedSpace.reindex R (Equiv.swap (0 : Fin 3) 1)
        (ReducedSpace.of R (OnCircles.mk ![[0, 1], [0], [1]] h))
      ≠ ReducedSpace.of R (OnCircles.mk ![[0, 1], [0], [1]] h) := by
  rw [ReducedSpace.reindex_swap_of R h (by decide)]
  exact ReducedSpace.of_first_ne_of_second R h _

end ChordDiagram

end
