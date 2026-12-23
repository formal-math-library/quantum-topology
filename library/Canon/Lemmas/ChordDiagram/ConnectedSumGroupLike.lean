/-
Connected sums of series of chord diagrams with coproduct equal to their square.
-/
import Canon.Lemmas.ChordDiagram.Completion
import Canon.Lemmas.ChordDiagram.CoproductLaws
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.ChordDiagram.SplitDeframe
import Canon.Lemmas.KashiwaraVergne.Friedrichs

/-!
# Connected sums of group-like series of chord diagrams

The coproduct of chord diagrams respects the connected sum along a circle, so the series with
coproduct equal to their tensor square are closed under connected sums, powers and inverses, and
the coefficient in degree one of the chord with both feet on a circle adds up under connected
sums.

## Main results

* `ChordDiagram.comul_connectedSum`: the coproduct of a connected sum.
* `ChordDiagram.Space.Completed.IsComulSquare.connectedSum`, `.pow`, `.of_mul_eq_one`.
* `ChordDiagram.Space.Completed.onlyOn_connectedSum_one`: the degree one of a connected sum.
-/

open scoped TensorProduct
open Finset

noncomputable section

namespace ChordDiagram

variable {k : ℕ}

/-- The chords of a code spliced along one circle. -/
theorem toFinset_flat_sumWords_circles (i : Fin k) (u : Fin 1 → List ℕ) (w : Fin k → List ℕ) :
    (flat (sumWords i u w)).toFinset
      = (flat u).toFinset.image (fun a => 2 * a + 1) ∪ (flat w).toFinset.image fun a => 2 * a := by
  ext x
  simp only [List.mem_toFinset, Finset.mem_union, Finset.mem_image, mem_flat, sumWords, spliceWords]
  constructor
  · rintro ⟨c, hc⟩
    by_cases h : c = i
    · subst h
      rw [prependAt_self, List.mem_append, List.mem_map, List.mem_map] at hc
      rcases hc with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · exact Or.inl ⟨a, ⟨0, ha⟩, rfl⟩
      · exact Or.inr ⟨a, ⟨c, ha⟩, rfl⟩
    · rw [prependAt_of_ne _ h, List.mem_map] at hc
      obtain ⟨a, ha, rfl⟩ := hc
      exact Or.inr ⟨a, ⟨c, ha⟩, rfl⟩
  · rintro (⟨a, ⟨e, ha⟩, rfl⟩ | ⟨a, ⟨c, ha⟩, rfl⟩)
    · obtain rfl : e = 0 := Subsingleton.elim _ _
      exact ⟨i, by rw [prependAt_self]; exact List.mem_append_left _ (List.mem_map_of_mem ha)⟩
    · refine ⟨c, ?_⟩
      by_cases h : c = i
      · subst h
        rw [prependAt_self]
        exact List.mem_append_right _ (List.mem_map_of_mem ha)
      · rw [prependAt_of_ne _ h]
        exact List.mem_map_of_mem ha

/-- Keeping chords in a code spliced along one circle is splicing the two codes with their kept
chords. -/
theorem restrict_sumWords_circles (i : Fin k) (u : Fin 1 → List ℕ) (w : Fin k → List ℕ)
    (J₁ J₂ : Finset ℕ) :
    restrict (sumWords i u w) (J₁.image (fun a => 2 * a + 1) ∪ J₂.image fun a => 2 * a)
      = sumWords i (restrict u J₁) (restrict w J₂) := by
  have hev : ∀ l : List ℕ, (l.map fun a => 2 * a).filter
      (· ∈ J₁.image (fun a => 2 * a + 1) ∪ J₂.image fun a => 2 * a) =
        (l.filter (· ∈ J₂)).map fun a => 2 * a := by
    intro l
    rw [List.filter_map]
    refine congrArg _ (List.filter_congr fun x _ => ?_)
    simp only [Function.comp_apply, decide_eq_decide, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨a, _, h⟩ | ⟨a, ha, h⟩)
      · exact absurd h (two_mul_add_one_ne_two_mul a x)
      · exact injective_two_mul h ▸ ha
    · exact fun hx => Or.inr ⟨x, hx, rfl⟩
  have hodd : ∀ l : List ℕ, (l.map fun a => 2 * a + 1).filter
      (· ∈ J₁.image (fun a => 2 * a + 1) ∪ J₂.image fun a => 2 * a) =
        (l.filter (· ∈ J₁)).map fun a => 2 * a + 1 := by
    intro l
    rw [List.filter_map]
    refine congrArg _ (List.filter_congr fun x _ => ?_)
    simp only [Function.comp_apply, decide_eq_decide, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨a, ha, h⟩ | ⟨a, _, h⟩)
      · exact injective_two_mul_add_one h ▸ ha
      · exact absurd h.symm (two_mul_add_one_ne_two_mul x a)
    · exact fun hx => Or.inl ⟨x, hx, rfl⟩
  funext c
  unfold restrict sumWords spliceWords
  by_cases h : c = i
  · subst h
    rw [prependAt_self, prependAt_self, List.filter_append, hodd, hev]
  · rw [prependAt_of_ne _ h, prependAt_of_ne _ h, hev]

variable (R : Type*) [CommRing R]

/-- **The coproduct respects connected sums**: the coproduct of a connected sum is the connected
sum of the coproducts, factor by factor. -/
theorem comul_connectedSum (i : Fin k) (a : Space R 1) (x : Space R k) :
    comul R k (Space.connectedSum i a x) =
      TensorProduct.map₂ (Space.connectedSum i) (Space.connectedSum i) (comul R 1 a)
        (comul R k x) := by
  have h : (Space.connectedSum (R := R) i).compr₂ (comul R k) =
      (TensorProduct.map₂ (Space.connectedSum i) (Space.connectedSum i)).compl₁₂ (comul R 1)
        (comul R k) := by
    refine Space.hom_ext fun D => Space.hom_ext fun E => ?_
    obtain ⟨u, hu, rfl⟩ := D.exists_mk
    obtain ⟨v, hv, rfl⟩ := E.exists_mk
    rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, Space.connectedSum_of_mk,
      comul_ofWords R (hu.sumWords i hv), ← Space.ofWords_of_isCode R hu,
      ← Space.ofWords_of_isCode R hv, comul_ofWords R hu, comul_ofWords R hv]
    unfold comulWords
    rw [toFinset_flat_sumWords_circles, sum_powerset_union_image injective_two_mul_add_one
      injective_two_mul two_mul_add_one_ne_two_mul]
    simp only [map_sum, LinearMap.sum_apply]
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun J₁ _ => ?_
    refine Finset.sum_congr rfl fun J₂ _ => ?_
    rw [TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul, restrict_sumWords_circles,
      image_union_image_sdiff injective_two_mul_add_one injective_two_mul
        two_mul_add_one_ne_two_mul, restrict_sumWords_circles,
      Space.ofWords_of_isCode R (hu.restrict _), Space.ofWords_of_isCode R (hv.restrict _),
      Space.ofWords_of_isCode R (hu.restrict _), Space.ofWords_of_isCode R (hv.restrict _),
      Space.connectedSum_of_mk, Space.connectedSum_of_mk]
  exact LinearMap.congr_fun (LinearMap.congr_fun h a) x

namespace Space.Completed

variable {R}

/-- The coproduct of a series of chord diagrams is its tensor square, degree by degree. -/
def IsComulSquare (G : Space.Completed R k) : Prop :=
  ∀ n, ChordDiagram.comul R k (G n : Space R k) =
    ∑ p ∈ antidiagonal n, (G p.1 : Space R k) ⊗ₜ[R] (G p.2 : Space R k)

/-- A connected sum of two series with coproduct equal to their square has this property. -/
theorem IsComulSquare.connectedSum {a : Space.Completed R 1} {x : Space.Completed R k}
    (ha : IsComulSquare a) (hx : IsComulSquare x) (i : Fin k) :
    IsComulSquare (Space.Completed.connectedSum i a x) := by
  intro n
  simp only [Space.Completed.connectedSum_apply, map_sum, comul_connectedSum, ha _, hx _,
    LinearMap.sum_apply, TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun s => ⟨(s.2.2.1 + s.2.1.1, s.2.2.2 + s.2.1.2),
      ⟨(s.2.2.2, s.2.1.2), (s.2.2.1, s.2.1.1)⟩⟩)
    (fun t => ⟨(t.2.2.1 + t.2.1.1, t.2.2.2 + t.2.1.2),
      ⟨(t.2.2.2, t.2.1.2), (t.2.2.1, t.2.1.1)⟩⟩)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨⟨p, q⟩, ⟨⟨b, c⟩, ⟨d, e⟩⟩⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
      and_true] at h ⊢
    omega
  · rintro ⟨⟨p, q⟩, ⟨⟨b, c⟩, ⟨d, e⟩⟩⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal,
      and_true] at h ⊢
    omega
  · rintro ⟨⟨p, q⟩, ⟨⟨b, c⟩, ⟨d, e⟩⟩⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
    obtain ⟨-, hbc, hde⟩ := h
    subst hbc hde
    rfl
  · rintro ⟨⟨p, q⟩, ⟨⟨b, c⟩, ⟨d, e⟩⟩⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at h
    obtain ⟨-, hbc, hde⟩ := h
    subst hbc hde
    rfl

variable (R) in
/-- The unit has coproduct equal to its square. -/
theorem isComulSquare_one : IsComulSquare (1 : Space.Completed R 1) := by
  intro n
  rcases n with _ | n
  · rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, Space.Completed.one_apply, if_pos rfl,
      comul_one]
  · rw [Space.Completed.one_apply, if_neg (Nat.succ_ne_zero n), map_zero]
    refine (Finset.sum_eq_zero fun p hp => ?_).symm
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases Nat.eq_zero_or_pos p.1 with h | h
    · rw [Space.Completed.one_apply p.2, if_neg (by omega), TensorProduct.tmul_zero]
    · rw [Space.Completed.one_apply p.1, if_neg (by omega), TensorProduct.zero_tmul]

/-- A power of a series with coproduct equal to its square has this property. -/
theorem IsComulSquare.pow {a : Space.Completed R 1} (ha : IsComulSquare a) (m : ℕ) :
    IsComulSquare (a ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact isComulSquare_one R
  | succ m ih =>
    rw [pow_succ', Space.Completed.mul_eq_connectedSum]
    exact ha.connectedSum ih 0

variable (R) in
/-- The series in the tensor square with the terms of a series, carried over by a map of
algebras. -/
def mapSeries (f : Space R 1 →ₐ[R] Space R 1 ⊗[R] Space R 1) :
    Space.Completed R 1 →ₐ[R] GradedCompletion
      (fun _ : ℕ => (⊤ : Submodule R (Space R 1 ⊗[R] Space R 1))) :=
  (GradedCompletion.map f fun _ _ _ => Submodule.mem_top).comp
    (Space.Completed.equivGradedCompletion (R := R)).toAlgHom

/-- The terms of a series carried over to the tensor square. -/
theorem component_mapSeries (f : Space R 1 →ₐ[R] Space R 1 ⊗[R] Space R 1)
    (a : Space.Completed R 1) (d : ℕ) :
    GradedCompletion.component _ d (mapSeries R f a) = f (a d : Space R 1) :=
  (GradedCompletion.component_map f (fun _ _ _ => Submodule.mem_top) d _).trans
    (congrArg f (Space.Completed.component_equivGradedCompletion a d))

/-- The coproduct as a map of algebras. -/
def comulHom : Space R 1 →ₐ[R] Space R 1 ⊗[R] Space R 1 :=
  AlgHom.ofLinearMap (ChordDiagram.comul R 1) (ChordDiagram.comul_one R) (ChordDiagram.comul_mul R)

/-- A series has coproduct equal to its square exactly when `δ a = (a ⊗ 1) (1 ⊗ a)`. -/
theorem isComulSquare_iff_mapSeries (a : Space.Completed R 1) :
    IsComulSquare a ↔ mapSeries R comulHom a =
      mapSeries R Algebra.TensorProduct.includeLeft a *
        mapSeries R Algebra.TensorProduct.includeRight a := by
  have key : ∀ d, GradedCompletion.component _ d (mapSeries R Algebra.TensorProduct.includeLeft a *
      mapSeries R Algebra.TensorProduct.includeRight a) =
      ∑ p ∈ antidiagonal d, (a p.1 : Space R 1) ⊗ₜ[R] (a p.2 : Space R 1) := fun d => by
    rw [GradedCompletion.component_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [component_mapSeries, component_mapSeries, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul]
  constructor
  · intro h
    refine GradedCompletion.ext fun d => ?_
    rw [key, component_mapSeries]
    exact h d
  · intro h d
    rw [← key, ← h, component_mapSeries]
    rfl

/-- An inverse of a series with coproduct equal to its square has this property. -/
theorem IsComulSquare.of_mul_eq_one {a b : Space.Completed R 1} (ha : IsComulSquare a)
    (h : a * b = 1) : IsComulSquare b := by
  rw [isComulSquare_iff_mapSeries] at ha ⊢
  have h1 : mapSeries R comulHom b * (mapSeries R Algebra.TensorProduct.includeLeft a *
      mapSeries R Algebra.TensorProduct.includeRight a) = 1 := by
    rw [← ha, ← map_mul, mul_comm b, h, map_one]
  have hc : ∀ x y : Space.Completed R 1, Commute (mapSeries R Algebra.TensorProduct.includeLeft x)
      (mapSeries R Algebra.TensorProduct.includeRight y) := fun x y => by
    refine GradedCompletion.ext fun d => ?_
    rw [GradedCompletion.component_mul, GradedCompletion.component_mul,
      ← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  have h2 : (mapSeries R Algebra.TensorProduct.includeLeft a *
      mapSeries R Algebra.TensorProduct.includeRight a) *
      (mapSeries R Algebra.TensorProduct.includeLeft b *
        mapSeries R Algebra.TensorProduct.includeRight b) = 1 := by
    rw [mul_assoc, ← mul_assoc (mapSeries R Algebra.TensorProduct.includeRight a),
      ← (hc b a).eq, mul_assoc, ← map_mul, h, map_one, mul_one, ← map_mul, h, map_one]
  exact left_inv_eq_right_inv h1 h2

/-- The inverse of a series that begins with the diagram without chords and has coproduct equal
to its square has this property. -/
theorem IsComulSquare.ringInverse {a : Space.Completed R 1} (ha : IsComulSquare a)
    (h0 : (a 0 : Space R 1) = 1) : IsComulSquare (Ring.inverse a) :=
  ha.of_mul_eq_one (Ring.mul_inverse_cancel a (Space.Completed.isUnit_of_apply_zero a h0))

/-- A connected sum begins with the diagram without chords when both series do. -/
theorem connectedSum_apply_zero_of_one {a : Space.Completed R 1} {x : Space.Completed R k}
    (ha : (a 0 : Space R 1) = 1) (hx : (x 0 : Space R k) = Space.ofWords R fun _ => [])
    (i : Fin k) :
    (Space.Completed.connectedSum i a x 0 : Space R k) = Space.ofWords R fun _ => [] := by
  rw [Space.Completed.connectedSum_apply_zero, ha, hx, Space.one_eq_of,
    Space.connectedSum_of_empty]

/-- A diagram on one circle joined to the empty diagram keeps its chords on that circle. -/
theorem onlyOn_connectedSum_empty (i c : Fin k) {g : ℕ → R} (hg : g 0 = 0) (A : Space R 1) :
    onlyOn R c g (Space.connectedSum i A (Space.ofWords R fun _ => [])) =
      if i = c then onlyOn R 0 g A else 0 := by
  have hempty : IsCode (fun _ : Fin k => ([] : List ℕ)) := fun _ _ ha => absurd ha List.not_mem_nil
  have h : (onlyOn R c g).comp
      ((Space.connectedSum i).flip (Space.ofWords R fun _ => [])) =
        if i = c then onlyOn R 0 g else 0 := by
    refine Space.hom_ext fun D => ?_
    obtain ⟨u, hu, rfl⟩ := D.exists_mk
    rw [LinearMap.comp_apply, LinearMap.flip_apply, Space.ofWords_of_isCode R hempty,
      Space.connectedSum_of_mk, onlyOn_ofWords R c g (hu.sumWords i hempty), onlyWords]
    by_cases hc : i = c
    · subst hc
      rw [if_pos rfl, ← Space.ofWords_of_isCode R hu, onlyOn_ofWords R 0 g hu, onlyWords,
        if_pos (fun d hd => absurd (Subsingleton.elim d 0) hd), if_pos fun d hd => by
          rw [sumWords, spliceWords, prependAt_of_ne _ hd, List.map_nil]]
      rw [sumWords, spliceWords, prependAt_self, List.length_append, List.length_map,
        List.length_map, List.length_nil, Nat.add_zero]
    · rw [if_neg hc, LinearMap.zero_apply]
      split_ifs with hall
      · rw [sumWords, spliceWords, prependAt_of_ne _ (Ne.symm hc), List.map_nil]
        simpa using hg
      · rfl
  exact (LinearMap.congr_fun h A).trans (by split_ifs <;> rfl)

/-- **Degree one of a connected sum**: the coefficient of the chord with both feet on a circle
adds up. -/
theorem onlyOn_connectedSum_one {a : Space.Completed R 1} {x : Space.Completed R k}
    (ha : (a 0 : Space R 1) = 1) (hx : (x 0 : Space R k) = Space.ofWords R fun _ => [])
    (i c : Fin k) :
    onlyOn R c (fun _ => (1 : R)) (Space.Completed.connectedSum i a x 1 : Space R k) =
      (if i = c then onlyOn R 0 (fun _ => (1 : R)) (a 1 : Space R 1) else 0) +
        onlyOn R c (fun _ => (1 : R)) (x 1 : Space R k) := by
  rw [Space.Completed.connectedSum_apply, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, map_add, add_comm]
  congr 1
  · rw [hx, onlyOn_congr_of_mem_degree R c (g := fun _ => (1 : R))
      (g' := fun j => if j = 1 then (1 : R) else 0) rfl
      (hx ▸ Space.connectedSum_mem_degree i (a 1).2 (x 0).2),
      onlyOn_connectedSum_empty i c (if_neg zero_ne_one) _,
      onlyOn_congr_of_mem_degree R (0 : Fin 1) (g := fun j => if j = 1 then (1 : R) else 0)
      (g' := fun _ => (1 : R)) rfl (a 1).2]
  · rw [ha, Space.one_eq_of, Space.connectedSum_of_empty]

end Space.Completed

end ChordDiagram

end
