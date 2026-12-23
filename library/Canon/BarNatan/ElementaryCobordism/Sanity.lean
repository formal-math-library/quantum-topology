import Canon.BarNatan.ElementaryCobordism
import Canon.BarNatan.CobordismDegree
import Canon.BarNatan.Cob3
import Canon.Lemmas.BarNatan.KhovanovMatrix

/-!
# Tests for the cobordisms `S^i_j`

`S^i_j` is connected and of genus `0`, and it is the only such cobordism from `j` circles to `i`
circles, while connected cobordisms of every genus exist; its Euler characteristic is
`2 - i - j`.  The cylinder `S^1_1` is the identity of the circle, the cup followed by the cap is
the sphere `S^0_0`, a split followed by a merge has genus one, and two cylinders side by side are
not `S^2_2`.  Khovanov's topological field theory sends the pair of pants `S^1_2`, the cup
`S^1_0` and the cap `S^0_1` to the multiplication, the unit and the counit of its ring.
-/

namespace BarNatan

namespace ElementaryCobordismSanity

open Cobordism

/-- The number of components of the surface of a cobordism: the components with boundary, given
by their sets of ports, and the components without boundary. -/
def numComponents {k : ℕ} {O O' : Smoothing k} (C : Cobordism O O') : ℕ :=
  (Finset.univ.image C.cls).card + Multiset.card C.closed

/-- The sum of the genera of the components of the surface of a cobordism; for a connected
surface, its genus. -/
def totalGenus {k : ℕ} {O O' : Smoothing k} (C : Cobordism O O') : ℕ :=
  ∑ K ∈ Finset.univ.image C.cls, K.sup C.genus + C.closed.sum

/-- The connected cobordism of genus `g` from `j` circles to `i` circles. -/
def ofGenus (i j g : ℕ) : Cobordism (Smoothing.circles j) (Smoothing.circles i) where
  rel := ⊤
  decRel := fun _ _ => isTrue trivial
  rel_pair := fun q => q.elim0
  rel_pair' := fun q => q.elim0
  genus := fun _ => g
  genus_congr := fun _ _ _ => rfl
  closed := if i + j = 0 then {g} else 0

/-! ### The collections of circles -/

/-- The collection of `n` circles has `n` loops and no boundary point. -/
theorem card_loop_circles (n : ℕ) : Fintype.card (Smoothing.circles n).Loop = n :=
  Fintype.card_fin n

/-- There is a boundary circle unless `i = j = 0`. -/
theorem nonempty_port (i j : ℕ) (h : i + j ≠ 0) :
    Nonempty (Port (Smoothing.circles j) (Smoothing.circles i)) := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · have hi : 0 < i := by omega
    exact ⟨Sum.inr (Sum.inr (⟨0, hi⟩ : Fin i))⟩
  · exact ⟨Sum.inr (Sum.inl (⟨0, hj⟩ : Fin j))⟩

/-- Without circles there is no port. -/
theorem isEmpty_port_zero : IsEmpty (Port (Smoothing.circles 0) (Smoothing.circles 0)) :=
  show IsEmpty (Fin 0 ⊕ Fin 0 ⊕ Fin 0) from inferInstance

/-- The boundary of a cobordism from `j` circles to `i` circles consists of `j + i` circles. -/
theorem circleCount_circles_univ (i j : ℕ) :
    circleCount (Smoothing.circles j) (Smoothing.circles i) Finset.univ = j + i := by
  unfold circleCount
  have h1 : (Finset.univ.filter fun q : Fin 0 =>
      (Sum.inl q : Port (Smoothing.circles j) (Smoothing.circles i)) ∈ Finset.univ) = ∅ :=
    Finset.eq_empty_of_isEmpty _
  rw [h1, Finset.image_empty, Finset.card_empty, zero_add]
  simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ]
  exact (Fintype.card_sum (α := Fin j) (β := Fin i)).trans (by simp)

/-! ### Connectedness and genus -/

/-- All the boundary circles of `S^i_j` lie on the component through any of them. -/
theorem cls_elementary (i j : ℕ) (x : Port (Smoothing.circles j) (Smoothing.circles i)) :
    (elementary i j).cls x = Finset.univ := by
  ext y
  simp only [Cobordism.cls, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact trivial

/-- `S^i_j` has no component without boundary, unless `i = j = 0`. -/
theorem closed_elementary (i j : ℕ) (h : i + j ≠ 0) : (elementary i j).closed = 0 :=
  if_neg h

/-- `S^0_0` is the sphere: one component without boundary, of genus `0`, and nothing else. -/
theorem closed_elementary_zero : (elementary 0 0).closed = {0} :=
  rfl

/-- The components with boundary of `S^i_j`: one, unless `i = j = 0`. -/
theorem image_cls_elementary (i j : ℕ) (h : i + j ≠ 0) :
    Finset.univ.image (elementary i j).cls = {Finset.univ} := by
  ext K
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, cls_elementary]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h' => ⟨(nonempty_port i j h).some, h'.symm⟩⟩

/-- `S^i_j` is connected: its surface has exactly one component. -/
theorem numComponents_elementary (i j : ℕ) : numComponents (elementary i j) = 1 := by
  by_cases h : i + j = 0
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    have := isEmpty_port_zero
    simp [numComponents, elementary]
  · rw [numComponents, image_cls_elementary i j h, closed_elementary i j h]
    simp

/-- `S^i_j` has genus `0`. -/
theorem totalGenus_elementary (i j : ℕ) : totalGenus (elementary i j) = 0 := by
  by_cases h : i + j = 0
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    have := isEmpty_port_zero
    simp [totalGenus, elementary]
  · rw [totalGenus, image_cls_elementary i j h, closed_elementary i j h, Finset.sum_singleton]
    exact Nat.add_eq_zero_iff.2 ⟨Nat.le_zero.1 (Finset.sup_le fun _ _ => le_rfl), rfl⟩

/-- `S^i_j` is the only connected cobordism of genus `0` from `j` circles to `i` circles. -/
theorem eq_elementary_of_numComponents_of_totalGenus {i j : ℕ}
    (C : Cobordism (Smoothing.circles j) (Smoothing.circles i)) (h₁ : numComponents C = 1)
    (h₀ : totalGenus C = 0) : C = elementary i j := by
  by_cases h : i + j = 0
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    have := isEmpty_port_zero
    refine Cobordism.ext' (fun x => isEmptyElim x) (fun x => isEmptyElim x) ?_
    have hc : Multiset.card C.closed = 1 := by
      simpa [numComponents] using h₁
    obtain ⟨g, hg⟩ := Multiset.card_eq_one.1 hc
    have hg0 : g = 0 := by
      simpa [totalGenus, hg] using h₀
    rw [hg, hg0]
    rfl
  · obtain ⟨x₀⟩ := nonempty_port i j h
    have hpos : 0 < (Finset.univ.image C.cls).card :=
      Finset.card_pos.2 ⟨C.cls x₀, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hcard : (Finset.univ.image C.cls).card = 1 := by
      unfold numComponents at h₁
      omega
    have hclosed : C.closed = 0 := by
      unfold numComponents at h₁
      exact Multiset.card_eq_zero.1 (by omega)
    obtain ⟨K, hK⟩ := Finset.card_eq_one.1 hcard
    have hcls : ∀ x, C.cls x = K := fun x =>
      Finset.mem_singleton.1 (hK ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x))
    have hmem : ∀ x, x ∈ K := fun x => by
      rw [← hcls x]
      simp only [Cobordism.cls, Finset.mem_filter, Finset.mem_univ, true_and]
      exact C.rel.refl x
    have hrel : ∀ x y, C.rel.r x y := fun x y => by
      have hy : y ∈ C.cls x := hcls x ▸ hmem y
      simpa [Cobordism.cls] using hy
    have hgen : ∀ x, C.genus x = 0 := fun x => by
      have hs : K.sup C.genus = 0 := by
        unfold totalGenus at h₀
        rw [hK, Finset.sum_singleton] at h₀
        omega
      exact Nat.le_zero.1 ((Finset.le_sup (f := C.genus) (hmem x)).trans hs.le)
    exact Cobordism.ext' (fun x y => ⟨fun _ => trivial, fun _ => hrel x y⟩) hgen
      (hclosed.trans (closed_elementary i j h).symm)

/-- There are connected cobordisms from `j` circles to `i` circles of every genus `g`: the genus
`0` of `S^i_j` is the smallest possible one, and `S^i_j` is the one with `g = 0`. -/
theorem numComponents_totalGenus_ofGenus (i j g : ℕ) :
    numComponents (ofGenus i j g) = 1 ∧ totalGenus (ofGenus i j g) = g ∧
      (ofGenus i j g = elementary i j ↔ g = 0) := by
  have h₁ : numComponents (ofGenus i j g) = 1 := by
    by_cases h : i + j = 0
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      have := isEmpty_port_zero
      simp [numComponents, ofGenus]
    · have himg : Finset.univ.image (ofGenus i j g).cls = {Finset.univ} :=
        image_cls_elementary i j h
      rw [numComponents, himg, show (ofGenus i j g).closed = 0 from if_neg h]
      simp
  have h₂ : totalGenus (ofGenus i j g) = g := by
    by_cases h : i + j = 0
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      have := isEmpty_port_zero
      simp [totalGenus, ofGenus]
    · have himg : Finset.univ.image (ofGenus i j g).cls = {Finset.univ} :=
        image_cls_elementary i j h
      obtain ⟨x₀⟩ := nonempty_port i j h
      rw [totalGenus, himg, show (ofGenus i j g).closed = 0 from if_neg h, Finset.sum_singleton,
        Multiset.sum_zero, add_zero]
      exact le_antisymm (Finset.sup_le fun _ _ => le_rfl)
        (Finset.le_sup (f := (ofGenus i j g).genus) (Finset.mem_univ x₀))
  refine ⟨h₁, h₂, fun h => ?_, fun h => ?_⟩
  · rw [← h₂, h, totalGenus_elementary]
  · subst h
    rfl

/-- The Euler characteristic of `S^i_j` is `2 - i - j`, that of the sphere with `i + j`
holes. -/
theorem eulerChar_elementary (i j : ℕ) : (elementary i j).eulerChar = 2 - i - j := by
  by_cases h : i + j = 0
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    have := isEmpty_port_zero
    simp [eulerChar, elementary]
  · have hs : (Finset.univ.sup (elementary i j).genus : ℕ) = 0 :=
      Nat.le_zero.1 (Finset.sup_le fun _ _ => le_rfl)
    rw [eulerChar, image_cls_elementary i j h, closed_elementary i j h, Finset.sum_singleton,
      circleCount_circles_univ, hs, Multiset.map_zero, Multiset.sum_zero]
    push_cast
    ring

/-! ### The elementary cobordisms and their composites -/

/-- The pair of pants `S^1_2`, the cup `S^1_0` and the cap `S^0_1` have the Euler
characteristics `-1`, `1` and `1` of a sphere with three holes and of a disk. -/
theorem eulerChar_pants_cup_cap : (elementary 1 2).eulerChar = -1 ∧
    (elementary 1 0).eulerChar = 1 ∧ (elementary 0 1).eulerChar = 1 := by decide

/-- The cylinder: `S^1_1` is the identity cobordism of the circle. -/
theorem elementary_one_one : elementary 1 1 = Cobordism.id (Smoothing.circles 1) := by decide

/-- The cup followed by the cap is the sphere `S^0_0`. -/
theorem cup_comp_cap : (elementary 1 0).comp (elementary 0 1) = elementary 0 0 := by decide

/-- Composing through one circle stays within the cobordisms `S^i_j`: merging two circles and
then splitting the result in three is `S^3_2`. -/
theorem elementary_comp_through_one :
    (elementary 1 2).comp (elementary 3 1) = elementary 3 2 ∧
      (elementary 1 2).comp (elementary 2 1) = elementary 2 2 ∧
      (elementary 1 0).comp (elementary 2 1) = elementary 2 0 := by decide

/-- Splitting a circle in two and merging the two circles again gives the surface of genus one
with two boundary circles, which is not the cylinder `S^1_1`. -/
theorem split_comp_merge : (elementary 2 1).comp (elementary 1 2) = ofGenus 1 1 1 ∧
    (elementary 2 1).comp (elementary 1 2) ≠ elementary 1 1 := by decide

/-- Two cylinders side by side are not connected: the identity of two circles is not
`S^2_2`. -/
theorem id_circles_two_ne : Cobordism.id (Smoothing.circles 2) ≠ elementary 2 2 ∧
    numComponents (Cobordism.id (Smoothing.circles 2)) = 2 := by decide

/-- Unless it is the sphere, `S^i_j` is the cobordism of genus `0` without closed components all
of whose ports carry the same label. -/
theorem elementary_eq_ofLabel (i j : ℕ) (h : i + j ≠ 0) :
    elementary i j = Cobordism.ofLabel (fun _ => ()) (fun q => q.elim0) (fun q => q.elim0) :=
  Cobordism.ext' (fun _ _ => ⟨fun _ => rfl, fun _ => trivial⟩) (fun _ => rfl)
    (closed_elementary i j h)

/-! ### Khovanov's topological field theory -/

/-- Khovanov's functor sends the pair of pants `S^1_2` to the multiplication of the ring with
the basis `1`, `X` and `X² = 0`.  A state of a collection of circles is the set of the circles
that carry `X`; the matrix entry of `S^1_2` from a state of two circles to a state of one circle
is `1` when both carry equally many `X`, and `0` otherwise: `1 ⊗ 1 ↦ 1`, `1 ⊗ X ↦ X`,
`X ⊗ 1 ↦ X` and `X ⊗ X ↦ 0`. -/
theorem khovanovEntry_pants (S : Finset (Smoothing.circles 2).Loop)
    (S' : Finset (Smoothing.circles 1).Loop) :
    khovanovEntry (elementary 1 2) S S' = if S.card = S'.card then 1 else 0 := by
  revert S S'
  decide

/-- Khovanov's functor sends the cup `S^1_0` to the unit `1 ↦ 1` and the cap `S^0_1` to the
counit `1 ↦ 0`, `X ↦ 1`. -/
theorem khovanovEntry_cup_cap :
    (∀ S' : Finset (Smoothing.circles 1).Loop,
      khovanovEntry (elementary 1 0) ∅ S' = if S' = ∅ then 1 else 0) ∧
    ∀ S : Finset (Smoothing.circles 1).Loop,
      khovanovEntry (elementary 0 1) S ∅ = if S = ∅ then 0 else 1 := by decide

end ElementaryCobordismSanity

end BarNatan
