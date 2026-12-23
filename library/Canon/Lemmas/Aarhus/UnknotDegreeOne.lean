import Canon.Jacobi.GaussianIntegral
import Canon.Jacobi.Symmetrization
import Canon.Lemmas.Jacobi.Forest.PBWFiltration
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Jacobi.SO3Gaussian
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Jacobi.ProductLaws
import Canon.Lemmas.Jacobi.TwoChords
import Canon.Lemmas.Jacobi.OneComponent

/-!
# The Gaussian integral of one variable in degree one

With one colour, a diagram without strut components that has more legs than trivalent vertices
is zero, as two legs of one colour at one vertex are killed by AS. So only the term of degree
two contributes to the degree one of a formal Gaussian integral in one variable, and the weight
system of the cross product of it is read off from the closed diagram of its symmetrisation.
-/

noncomputable section

namespace Aarhus

namespace UnknotDegreeOne

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram

variable {D : TangleDiagram (Colour 1)}

/-- Exchanging two half-edges at a vertex together with an exchange of the legs that commutes
with the pairing identifies a diagram with the diagram with the exchanged slots, so its class is
zero. -/
theorem of_eq_zero_of_symmetry {v : D.V} {i j : Fin 3} (hij : i ≠ j) (g : Equiv.Perm D.L)
    (h : ∀ x, D.graph.pair (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))
          (halfEdgeEquiv (Equiv.refl D.V) g x)) =
        Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))
          (halfEdgeEquiv (Equiv.refl D.V) g (D.graph.pair x))) :
    of ℂ (colourKinds 1) D = 0 := by
  have hiso : TangleDiagram.Iso (colourKinds 1) D (D.swapSlots v i j) := by
    refine Iso.of_pair (D := D) (E := D.swapSlots v i j) (Equiv.refl _) g (fun x => ?_) (fun s => ?_)
    · change Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)) (D.graph.pair
        ((Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))).symm
          (halfEdgeEquiv (Equiv.refl D.V) g x))) = _
      rw [Equiv.symm_swap, h, Equiv.swap_apply_self]
      rfl
    · change List.Perm (D.legs s) ((D.legs s).map g)
      refine (List.perm_ext_iff_of_nodup (D.legs_nodup s)
        ((D.legs_nodup s).map g.injective)).mpr fun l => ?_
      have hmem : ∀ l, l ∈ D.legs s := fun l => by
        obtain ⟨t, ht⟩ := D.legs_cover l
        rwa [Subsingleton.elim t s] at ht
      exact iff_of_true (hmem l) (List.mem_map.mpr ⟨g.symm l, hmem _, by simp⟩)
  have e := (of_iso (k := ℂ) hiso).symm.trans (of_swapSlots D v hij)
  have h2 : (2 : ℂ) • of ℂ (colourKinds 1) D = 0 := by
    rw [two_smul]
    nth_rw 1 [e]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Two legs at one vertex: the class is zero. -/
theorem of_eq_zero_of_two_legs {l l' : D.L} (hl : l ≠ l') {v : D.V} {i j : Fin 3}
    (hi : D.graph.pair (Sum.inr l) = Sum.inl (v, i))
    (hj : D.graph.pair (Sum.inr l') = Sum.inl (v, j)) : of ℂ (colourKinds 1) D = 0 := by
  have hij : i ≠ j := by
    rintro rfl
    exact hl (Sum.inr_injective (D.graph.pair.injective (hi.trans hj.symm)))
  refine of_eq_zero_of_symmetry (v := v) hij (Equiv.swap l l') fun x => ?_
  have hi' : D.graph.pair (Sum.inl (v, i)) = Sum.inr l := by rw [← hi, D.graph.pair_pair]
  have hj' : D.graph.pair (Sum.inl (v, j)) = Sum.inr l' := by rw [← hj, D.graph.pair_pair]
  have ht : ∀ x, Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))
      (halfEdgeEquiv (Equiv.refl D.V) (Equiv.swap l l') x) =
      if x = Sum.inl (v, i) then Sum.inl (v, j) else if x = Sum.inl (v, j) then Sum.inl (v, i)
      else if x = Sum.inr l then Sum.inr l' else if x = Sum.inr l' then Sum.inr l else x := by
    rintro (⟨w, a⟩ | m)
    · simp [halfEdgeEquiv, Equiv.swap_apply_def]
    · simp [halfEdgeEquiv, Equiv.swap_apply_def]
      split_ifs <;> rfl
  rw [ht, ht]
  by_cases h1 : x = Sum.inl (v, i)
  · subst h1; simp [hi', hj']
  by_cases h2 : x = Sum.inl (v, j)
  · subst h2; simp [hi', hj', hl.symm, hij.symm]
  by_cases h3 : x = Sum.inr l
  · subst h3; simp [hi, hj]
  by_cases h4 : x = Sum.inr l'
  · subst h4; simp [hi, hj, hl.symm, hij.symm]
  simp only [h1, h2, h3, h4, if_false]
  have hne : ∀ y z, D.graph.pair y = z → x ≠ y → D.graph.pair x ≠ z := fun y z h hx h' =>
    hx (D.graph.pair.injective (h'.trans h.symm))
  rw [if_neg (hne _ _ hi h3), if_neg (hne _ _ hj h4), if_neg (hne _ _ hi' h1),
    if_neg (hne _ _ hj' h2)]

/-- A loop at a vertex beside a leg: the class is zero. -/
theorem of_eq_zero_of_loop {v : D.V} {i j : Fin 3}
    (h : D.graph.pair (Sum.inl (v, i)) = Sum.inl (v, j)) : of ℂ (colourKinds 1) D = 0 := by
  have hij : i ≠ j := by
    rintro rfl
    exact D.graph.pair_ne _ h
  refine of_eq_zero_of_symmetry (v := v) hij 1 fun x => ?_
  have e : ∀ x, halfEdgeEquiv (Equiv.refl D.V) (1 : Equiv.Perm D.L) x = x := by
    rintro (⟨w, a⟩ | m) <;> rfl
  have h' : D.graph.pair (Sum.inl (v, j)) = Sum.inl (v, i) := by rw [← h, D.graph.pair_pair]
  rw [e, e]
  by_cases h1 : x = Sum.inl (v, i)
  · subst h1; rw [Equiv.swap_apply_left, h, h', Equiv.swap_apply_right]
  by_cases h2 : x = Sum.inl (v, j)
  · subst h2; rw [Equiv.swap_apply_right, h, h', Equiv.swap_apply_left]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne]
  · exact fun e => h2 (D.graph.pair.injective (e.trans h'.symm))
  · exact fun e => h1 (D.graph.pair.injective (e.trans h.symm))

/-- More legs than vertices: the class of a diagram without strut components is zero. -/
theorem of_eq_zero_of_card_lt (hD : D.graph.LegsOnVertices)
    (h : Fintype.card D.V < Fintype.card D.L) : of ℂ (colourKinds 1) D = 0 := by
  choose p hp using hD
  obtain ⟨l, l', hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun l => (p l).1) h
  exact of_eq_zero_of_two_legs (i := (p l).2) (j := (p l').2) hne (hp l)
    ((hp l').trans (by rw [he]))

/-- The lollipop is zero: there are no other diagrams without strut components of degree one. -/
theorem of_eq_zero_of_degree_one (hD : D.graph.LegsOnVertices) (h : D.degree = 1) :
    of ℂ (colourKinds 1) D = 0 := by
  rcases lt_or_ge (Fintype.card D.V) (Fintype.card D.L) with hlt | hle
  · exact of_eq_zero_of_card_lt hD hlt
  have h2 : (Fintype.card D.V + Fintype.card D.L) / 2 = 1 := h
  have hL : 0 < Fintype.card D.L := by
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card D.V by omega)
    exact Fintype.card_pos_iff.mpr ⟨(D.linked_leg v).choose⟩
  have hdvd := D.two_dvd_card
  obtain ⟨l⟩ := Fintype.card_pos_iff.mp hL
  obtain ⟨⟨v, i⟩, hl⟩ := hD l
  have hVs : Subsingleton D.V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hLs : Subsingleton D.L := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ i := exists_ne i
  rcases hp : D.graph.pair (Sum.inl (v, j)) with ⟨w, k⟩ | m
  · rw [Subsingleton.elim w v] at hp
    exact of_eq_zero_of_loop hp
  · exfalso
    rw [Subsingleton.elim m l] at hp
    have := congrArg D.graph.pair hp
    rw [D.graph.pair_pair, hl] at this
    exact hj (Prod.ext_iff.mp (Sum.inl_injective this)).2

/-- The weight of the degree one of the gluing through struts weighted by `ε`. -/
def pairingWeight (ε : ℂ) : TangleSpace ℂ (colourKinds 1) →ₗ[ℂ] ℂ :=
  Space.epsilonWeight ℂ Empty.elim ∘ₗ Space.vertexProj ℂ Empty 2 ∘ₗ
    strutPairing (Matrix.of fun _ _ => ε)

/-- The gluing of a diagram without strut components keeps the number of trivalent vertices. -/
theorem strutPairing_mem (A : Matrix (Colour 1) (Colour 1) ℂ) (D : TangleDiagram (Colour 1)) :
    strutPairing A (of ℂ (colourKinds 1) D) ∈ Space.trivalentPart ℂ Empty (Fintype.card D.V) := by
  rw [strutPairing, lift_of, glueThroughStruts, LinearMap.smul_apply, LinearMap.sum_apply]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun e _ => ?_)
  rw [LinearMap.smul_apply, LinearMap.comp_apply, Space.relabelLegs_cls, joinEnds,
    LinearMap.comp_apply, Space.contract_cls, map_smul, Space.relabelLegs_cls]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Space.cls_mem_trivalentPart ℂ _))

/-- Only diagrams with two trivalent vertices have a degree one. -/
theorem pairingWeight_eq_zero (ε : ℂ) (D : TangleDiagram (Colour 1))
    (h : Fintype.card D.V ≠ 2) : pairingWeight ε (of ℂ (colourKinds 1) D) = 0 := by
  rw [pairingWeight, LinearMap.comp_apply, LinearMap.comp_apply,
    Space.vertexProj_of_mem_ne ℂ h (strutPairing_mem _ D), map_zero]

/-- The formal Poincaré–Birkhoff–Witt isomorphism of one colour. -/
def pbw : TangleSpace ℂ (colourKinds 1) ≃ₗ[ℂ]
    TangleSpace ℂ (fun _ : Fin 1 => SiteKind.interval) :=
  symmetrizationEquiv ℂ (List.finRange 1) (colourKinds 1) (fun _ => SiteKind.interval)
    (List.nodup_finRange 1) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (List.mem_finRange t) ht) (fun _ h => nomatch h)

/-- The weight of the closed diagram of a diagram on a strand. -/
def closedWeight : TangleSpace ℂ (fun _ : Fin 1 => SiteKind.interval) →ₗ[ℂ] ℂ :=
  so3Closed ℂ ∘ₗ closeUp ℂ (fun _ : Fin 1 => SiteKind.interval) (Or.inl rfl)

/-- The closed weight of the symmetrisation: the sum over the orders of the legs. -/
theorem closedWeight_pbw (D : TangleDiagram (Colour 1)) :
    closedWeight (pbw (of ℂ (colourKinds 1) D)) = ((D.numLegs 0).factorial : ℂ)⁻¹ *
      ((D.legs 0).permutations.map fun l =>
        ∑ c : D.L → Fin 3, D.graph.stateSum (epsilon ℂ) c * so3Loop ℂ (l.map c)).sum := by
  have e : pbw (of ℂ (colourKinds 1) D) = symmetrization ℂ (List.finRange 1) (colourKinds 1)
      (fun _ => SiteKind.interval) (List.nodup_finRange 1) (fun _ _ => ⟨rfl, rfl⟩)
      (fun t ht => absurd (List.mem_finRange t) ht) (of ℂ (colourKinds 1) D) := rfl
  refine (congrArg closedWeight (e.trans (lift_of _ _ _ _ _ _ _))).trans ?_
  rw [map_smul, map_list_sum, List.map_map, List.finRange_succ,
    List.finRange_zero, List.map_nil]
  unfold reorderings
  simp only [List.foldr_cons, List.foldr_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    smul_eq_mul, List.map_map]
  congr 2
  refine List.map_congr_left fun l hl => ?_
  simp only [Function.comp_apply, closedWeight, LinearMap.comp_apply, closeUp_of, so3Closed_of,
    so3Sum, Finset.univ_unique, Finset.prod_singleton]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 2
  exact congrArg (List.map c) (setLegs_legs_self D (List.mem_permutations.mp hl))

/-- The trace of one matrix of the cross product is zero. -/
theorem so3Loop_singleton (a : Fin 3) : so3Loop ℂ [a] = 0 := by
  have h : so3Loop ℤ [a] = 0 := by revert a; decide
  rw [so3Loop_intCast, h, Int.cast_zero]

/-- The trace of the product of two matrices of the cross product. -/
theorem so3Loop_pair (a b : Fin 3) : so3Loop ℂ [a, b] = if a = b then -2 else 0 := by
  have h : so3Loop ℤ [a, b] = if a = b then -2 else 0 := by revert a b; decide
  rw [so3Loop_intCast, h]
  split_ifs <;> simp

/-- In degree two `ε` times the weight of the closed symmetrisation is twice the weight of the
gluing through a strut weighted by `ε`. -/
theorem closedWeight_pbw_degree_two (hD : D.graph.LegsOnVertices) (h : D.degree = 2) (ε : ℂ) :
    ε * closedWeight (pbw (of ℂ (colourKinds 1) D)) =
      2 * pairingWeight ε (of ℂ (colourKinds 1) D) := by
  rcases lt_or_ge (Fintype.card D.V) (Fintype.card D.L) with hlt | hle
  · simp [of_eq_zero_of_card_lt hD hlt]
  have h2 : (Fintype.card D.V + Fintype.card D.L) / 2 = 2 := h
  have hL : 0 < Fintype.card D.L := by
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card D.V by omega)
    exact Fintype.card_pos_iff.mpr ⟨(D.linked_leg v).choose⟩
  have hdvd := D.two_dvd_card
  have hmem : ∀ l, l ∈ D.legs 0 := fun l => by
    obtain ⟨t, ht⟩ := D.legs_cover l
    rwa [Subsingleton.elim t 0] at ht
  have hlen : (D.legs 0).length = Fintype.card D.L := by
    rw [← List.toFinset_card_of_nodup (D.legs_nodup 0), ← Finset.card_univ]
    exact congrArg _ (Finset.eq_univ_iff_forall.mpr fun l => List.mem_toFinset.mpr (hmem l))
  rw [closedWeight_pbw]
  rcases (show Fintype.card D.L = 1 ∨ Fintype.card D.L = 2 by omega) with hL1 | hL2
  · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp (hlen.trans hL1)
    rw [pairingWeight_eq_zero ε D (by omega), ha, mul_zero]
    simp [List.permutations, List.permutationsAux_cons, so3Loop_singleton]
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp (hlen.trans hL2)
  have hne : a ≠ b := by
    have := D.legs_nodup 0
    rw [hab] at this
    simpa using this
  have hnum : D.numLegs 0 = 2 := hlen.trans hL2
  have hloop : ∀ c : D.L → Fin 3, so3Loop ℂ [c a, c b] = if c a = c b then -2 else 0 := fun c =>
    so3Loop_pair _ _
  have hloop' : ∀ c : D.L → Fin 3, so3Loop ℂ [c b, c a] = if c a = c b then -2 else 0 := fun c =>
    (so3Loop_pair _ _).trans (by simp only [eq_comm])
  rw [hnum, hab, show ([a, b] : List D.L).permutations = [[a, b], [b, a]] by
    simp [List.permutations, List.permutationsAux_cons]]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hloop, hloop']
  rw [pairingWeight, LinearMap.comp_apply, LinearMap.comp_apply,
    Space.vertexProj_of_mem ℂ 2 ((show Fintype.card D.V = 2 by omega) ▸ strutPairing_mem _ D),
    epsilonWeight_strutPairing _ (Submodule.subset_span ⟨D, hD, rfl⟩), so3Polynomial_of, map_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, MvPolynomial.wickPairing_prod_X, smul_eq_mul]
  have hcard : Fintype.card D.L / 2 = 1 := by omega
  have hall : ∀ e : Fin (Fintype.card D.L / 2) × Bool ≃ D.L,
      (∏ j, scalarExtension ℂ 1 (Matrix.of fun _ _ => ε) (D.site (e (j, false)), c (e (j, false)))
        (D.site (e (j, true)), c (e (j, true)))) = if c a = c b then ε else 0 := by
    intro e
    have : Unique (Fin (Fintype.card D.L / 2)) := by rw [hcard]; infer_instance
    rw [Fintype.prod_unique, scalarExtension]
    refine if_congr ?_ rfl rfl
    have hor : ∀ l, l = a ∨ l = b := fun l => by simpa [hab] using hmem l
    have hd : e (default, false) ≠ e (default, true) := fun h => by
      simpa using congrArg Prod.snd (e.injective h)
    rcases hor (e (default, false)) with h1 | h1 <;> rcases hor (e (default, true)) with h2 | h2 <;>
      rw [h1, h2] at hd ⊢
    · exact absurd rfl hd
    · exact eq_comm
    · exact absurd rfl hd
  rw [Finset.sum_congr rfl fun e _ => hall e, Finset.sum_const, Finset.card_univ,
    Fintype.card_equiv (Fintype.equivOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hcard, hL2])),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hcard]
  split_ifs
  · norm_num [Nat.factorial]
    ring
  · simp

/-- The degree one of a perturbation without strut components comes from its term of degree
two. -/
theorem pairingWeight_eq_zero_of_mem (ε : ℂ) {d : ℕ} (hd : d ≠ 2)
    {x : TangleSpace ℂ (colourKinds 1)} (hx : x ∈ degreePart ℂ (colourKinds 1) d)
    (hs : x ∈ strutFreePart ℂ 1) : pairingWeight ε x = 0 := by
  rw [← degreeComponent_of_mem ℂ (colourKinds 1) hx]
  clear hx
  induction hs using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨D, hD, rfl⟩ := hz
    rw [degreeComponent_of]
    split_ifs with h
    · by_cases hV : Fintype.card D.V = 2
      · rcases lt_or_ge (Fintype.card D.V) (Fintype.card D.L) with hlt | hle
        · rw [of_eq_zero_of_card_lt hD hlt, map_zero]
        · exfalso
          have hdd : (Fintype.card D.V + Fintype.card D.L) / 2 = d := h
          have hdvd := D.two_dvd_card
          obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card D.V by omega)
          have : 0 < Fintype.card D.L := Fintype.card_pos_iff.mpr ⟨(D.linked_leg v).choose⟩
          omega
      · exact pairingWeight_eq_zero ε D hV
    · exact map_zero _
  | zero => rw [map_zero, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, map_smul, ha, smul_zero]

/-- In degree two the gluing is read off from the closed symmetrisation. -/
theorem pairingWeight_of_mem (ε : ℂ) {x : TangleSpace ℂ (colourKinds 1)}
    (hx : x ∈ degreePart ℂ (colourKinds 1) 2) (hs : x ∈ strutFreePart ℂ 1) :
    ε * closedWeight (pbw x) = 2 * pairingWeight ε x := by
  rw [← degreeComponent_of_mem ℂ (colourKinds 1) hx]
  clear hx
  induction hs using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨D, hD, rfl⟩ := hz
    rw [degreeComponent_of]
    split_ifs with h
    · exact closedWeight_pbw_degree_two hD h ε
    · simp
  | zero => simp
  | add a b _ _ ha hb => simp [map_add, ha, hb, mul_add]
  | smul r a _ ha =>
    simp only [map_smul, smul_eq_mul]
    linear_combination r * ha

/-- Without strut components nothing is left in degree one. -/
theorem eq_zero_of_mem_degree_one {x : TangleSpace ℂ (colourKinds 1)}
    (hx : x ∈ degreePart ℂ (colourKinds 1) 1) (hs : x ∈ strutFreePart ℂ 1) : x = 0 := by
  rw [← degreeComponent_of_mem ℂ (colourKinds 1) hx]
  clear hx
  induction hs using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨D, hD, rfl⟩ := hz
    rw [degreeComponent_of]
    split_ifs with h
    · exact of_eq_zero_of_degree_one hD h
    · rfl
  | zero => rw [map_zero]
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]

end UnknotDegreeOne

end Aarhus
