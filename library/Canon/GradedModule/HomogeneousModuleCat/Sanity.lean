/-
Tests for the category of graded modules and homogeneous maps.
-/
import Canon.GradedModule.HomogeneousModuleCat

/-!
# Tests for graded modules and homogeneous maps

* Examples: the ring placed in any degree, and the plane with one axis in degree `0` and one in
  degree `1`.
* What the decomposition says: an element of two different degrees is zero, so a module all of
  whose parts are everything is not graded.
* Morphisms: the identity from the ring in degree `0` to the ring in degree `1` is a morphism of
  degree `1` and of no other degree; rings in any two degrees are isomorphic; a map which sends
  `1` to a sum of elements of two degrees is not a morphism, and neither is the exchange of the
  two axes.
* The tensor product adds degrees, the unit lives in degree `0`, and the braiding has no sign.
-/

noncomputable section

universe u

namespace HomogeneousModuleCatSanity

open CategoryTheory MonoidalCategory HomogeneousModuleCat
open scoped TensorProduct

variable (R : Type u) [CommRing R]

/-- The ring in degree `d`. -/
def shifted (d : ℤ) : HomogeneousModuleCat R :=
  ⟨ModuleCat.of R R, fun n => unitPart R (n - d),
    Soergel.Internal.isInternal_comp_equiv _ isInternal_unitPart (Equiv.subRight d)⟩

/-- The parts of the plane: the first axis in degree `0`, the second in degree `1`. -/
def planePart (n : ℤ) : Submodule R (R × R) :=
  if n = 0 then LinearMap.range (LinearMap.inl R R R)
  else if n = 1 then LinearMap.range (LinearMap.inr R R R) else ⊥

/-- The plane is the direct sum of its parts. -/
theorem isInternal_planePart : DirectSum.IsInternal (planePart R) := by
  refine Soergel.Internal.isInternal_of_proj _ ?_
    (fun n => if n = 0 then LinearMap.inl R R R ∘ₗ LinearMap.fst R R R
      else if n = 1 then LinearMap.inr R R R ∘ₗ LinearMap.snd R R R else 0)
    (fun n v hv => ?_) (fun i j hij v hv => ?_)
  · refine eq_top_iff.2 fun v _ => ?_
    have h : v = LinearMap.inl R R R v.1 + LinearMap.inr R R R v.2 := by simp
    rw [h]
    exact add_mem (Submodule.mem_iSup_of_mem 0 (by simp [planePart]))
      (Submodule.mem_iSup_of_mem 1 (by simp [planePart]))
  · by_cases h0 : n = 0
    · subst h0
      obtain ⟨a, rfl⟩ : ∃ a, LinearMap.inl R R R a = v := by simpa [planePart] using hv
      simp
    · by_cases h1 : n = 1
      · subst h1
        obtain ⟨a, rfl⟩ : ∃ a, LinearMap.inr R R R a = v := by simpa [planePart] using hv
        simp
      · obtain rfl : v = 0 := by simpa [planePart, h0, h1] using hv
        simp
  · by_cases j0 : j = 0
    · subst j0
      obtain ⟨a, rfl⟩ : ∃ a, LinearMap.inl R R R a = v := by simpa [planePart] using hv
      by_cases i1 : i = 1 <;> simp [hij, i1]
    · by_cases j1 : j = 1
      · subst j1
        obtain ⟨a, rfl⟩ : ∃ a, LinearMap.inr R R R a = v := by simpa [planePart] using hv
        by_cases i0 : i = 0 <;> simp [hij, i0]
      · obtain rfl : v = 0 := by simpa [planePart, j0, j1] using hv
        simp

/-- The plane with its two axes in the degrees `0` and `1`. -/
def plane : HomogeneousModuleCat R :=
  ⟨ModuleCat.of R (R × R), planePart R, isInternal_planePart R⟩

variable {R}

/-- An element of a graded module of two different degrees is zero. -/
theorem eq_zero_of_mem_part_of_mem_part (M : HomogeneousModuleCat R) {m n : ℤ} (h : m ≠ n)
    (x : M.carrier) (hm : x ∈ M.part m) (hn : x ∈ M.part n) : x = 0 :=
  Submodule.disjoint_def.1 (M.isInternal.submodule_iSupIndep.pairwiseDisjoint h) x hm hn

/-- A graded module with two parts that are everything is zero. -/
theorem subsingleton_of_part_eq_top (M : HomogeneousModuleCat R) (h0 : M.part 0 = ⊤)
    (h1 : M.part 1 = ⊤) : Subsingleton M.carrier :=
  ⟨fun _ _ => sub_eq_zero.1 (eq_zero_of_mem_part_of_mem_part M zero_ne_one _
    (h0 ▸ Submodule.mem_top) (h1 ▸ Submodule.mem_top))⟩

/-- A map may raise all degrees by a number other than zero: between rings in two degrees, the
identity is a morphism. -/
theorem exists_shift (d e : ℤ) :
    ∃ f : shifted R d ⟶ shifted R e, f.hom = LinearMap.id ∧
      f.hom.IsHomogeneousOfDegree (shifted R d).part (shifted R e).part (e - d) := by
  have h : (LinearMap.id : R →ₗ[R] R).IsHomogeneousOfDegree (shifted R d).part
      (shifted R e).part (e - d) := fun n x hx => by
    show x ∈ unitPart R (n + (e - d) - e)
    rwa [show n + (e - d) - e = n - d by omega]
  exact ⟨⟨LinearMap.id, e - d, h⟩, rfl, h⟩

/-- A positive degree goes upwards: the identity from the ring in degree `0` to the ring in
degree `1` has degree `1`. -/
theorem isHomogeneousOfDegree_one :
    (LinearMap.id : R →ₗ[R] R).IsHomogeneousOfDegree (unitPart R)
      (fun n => unitPart R (n - 1)) 1 := fun n x hx => by
  simpa using hx

/-- The identity from the ring in degree `0` to the ring in degree `1` has no degree but `1`. -/
theorem degree_eq_one [Nontrivial R] {d : ℤ}
    (h : (LinearMap.id : R →ₗ[R] R).IsHomogeneousOfDegree (unitPart R)
      (fun n => unitPart R (n - 1)) d) : d = 1 := by
  have h1 := h 0 (1 : R) (by simp [unitPart])
  rcases eq_zero_or_of_mem_unitPart h1 with h2 | h2
  · omega
  · exact absurd h2 one_ne_zero

/-- Rings in any two degrees are isomorphic. -/
theorem nonempty_shifted_iso (d e : ℤ) : Nonempty (shifted R d ≅ shifted R e) :=
  ⟨isoOfLinearEquiv (LinearEquiv.refl R R) (d := e - d) (d' := d - e)
    (fun n x hx => by
      show x ∈ unitPart R (n + (e - d) - e)
      rwa [show n + (e - d) - e = n - d by omega])
    (fun n x hx => by
      show x ∈ unitPart R (n + (d - e) - d)
      rwa [show n + (d - e) - d = n - e by omega])⟩

/-- A map to the plane whose value at `1` is the sum of elements of two degrees is not a
morphism. -/
theorem not_exists_diagonal [Nontrivial R] :
    ¬ ∃ f : shifted R 0 ⟶ plane R, f.hom = LinearMap.prod LinearMap.id LinearMap.id := by
  rintro ⟨⟨g, d, hd⟩, rfl⟩
  have h : ((1 : R), (1 : R)) ∈ planePart R (0 + d) :=
    hd 0 (1 : R) (by show (1 : R) ∈ unitPart R (0 - 0); simp [unitPart])
  rw [zero_add] at h
  by_cases h0 : d = 0
  · simp [planePart, h0] at h
  · by_cases h1 : d = 1
    · simp [planePart, h1] at h
    · simp [planePart, h0, h1] at h

/-- The exchange of the two axes of the plane has no degree. -/
theorem not_exists_swap [Nontrivial R] :
    ¬ ∃ f : plane R ⟶ plane R, f.hom = (LinearEquiv.prodComm R R R).toLinearMap := by
  rintro ⟨⟨g, d, hd⟩, rfl⟩
  have h : ((0 : R), (1 : R)) ∈ planePart R (0 + d) :=
    hd 0 ((1 : R), (0 : R)) (by show ((1 : R), (0 : R)) ∈ planePart R 0; simp [planePart])
  have h' : ((1 : R), (0 : R)) ∈ planePart R (1 + d) :=
    hd 1 ((0 : R), (1 : R)) (by show ((0 : R), (1 : R)) ∈ planePart R 1; simp [planePart])
  rw [zero_add] at h
  by_cases h1 : d = 1
  · subst h1
    simp [planePart] at h'
  · by_cases h0 : d = 0
    · simp [planePart, h0] at h
    · simp [planePart, h0, h1] at h

/-- The tensor product of elements of the degrees `d` and `e` has the degree `d + e`. -/
theorem one_tmul_one_mem (d e : ℤ) :
    (1 : R) ⊗ₜ[R] (1 : R) ∈ (shifted R d ⊗ shifted R e).part (d + e) :=
  tmul_mem_tensorPart (show (1 : R) ∈ unitPart R (d - d) by simp [unitPart])
    (show (1 : R) ∈ unitPart R (e - e) by simp [unitPart])

/-- The unit is the ring in degree `0`. -/
theorem part_unit :
    (𝟙_ (HomogeneousModuleCat R)).part 0 = ⊤ ∧ (𝟙_ (HomogeneousModuleCat R)).part 1 = ⊥ :=
  ⟨show unitPart R 0 = ⊤ from if_pos rfl, show unitPart R 1 = ⊥ from if_neg one_ne_zero⟩

/-- The exchange of factors carries no sign, also in odd degrees. -/
theorem braiding_shifted (x y : R) :
    (β_ (shifted R 1) (shifted R 1)).hom.hom (x ⊗ₜ[R] y) = y ⊗ₜ[R] x :=
  rfl

end HomogeneousModuleCatSanity

end
