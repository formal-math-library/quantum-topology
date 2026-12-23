/-
Counting the vertices at which one component of a marked diagram in the plane passes over another.
-/
import Canon.Lemmas.Diagram.MarkedBridge

/-!
# Counting overcrossings of two components

For a marked diagram in the plane and two different components `i` and `j`, the vertices at
which the `i`-th component passes over the `j`-th, read by the counterclockwise rule in the
plane itself, form a set of points of the plane.  Isotopies of the plane carry this set onto the
corresponding set of the new diagram, and each of the three moves changes it inside its disc
only, by two points or by none.  So the parity of the number of these vertices is kept by
isotopies and moves; it tells the clasp of two circles from two disjoint circles.

* `Diagram.MarkedDiagram.PassesOver`, `Diagram.MarkedDiagram.overPoints`: the reading of a vertex
  in the plane, and the set of vertices at which one component passes over another.
* `Diagram.MarkedDiagram.MoveEquivalentVia.ncard_overPoints_mod_two`: isotopies and moves keep
  the parity of the number of these vertices, for corresponding components.
* `Diagram.MarkedDiagram.not_moveEquivalentVia_clasp`: the clasp of the circle and the finger is
  not related by isotopies and moves to the two disjoint circles.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Diagram

namespace MarkedDiagram

variable {n n' : ℕ}

/-! ### Reading a vertex in the plane -/

/-- Read in the plane itself, the branch through the parameter `s` of the `i`-th curve passes
over the branch through the parameter `t` of the `j`-th curve: the half-branch of the second
which bounds the marked corner points to the left of the half-branch of the first which bounds
it. -/
def PassesOver (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n)
    (i : Fin n) (s : ℝ) (j : Fin n) (t : ℝ) : Prop :=
  0 < planeDet (D.aheadSign i s • deriv (D i) s) (D.aheadSign j t • deriv (D j) t)

/-- The vertices of a marked diagram in the plane at which the `i`-th component passes over the
`j`-th, as a set of points of the plane. -/
def overPoints (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n)
    (i j : Fin n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ s t, D i s = x ∧ D j t = x ∧ D.PassesOver i s j t}

/-- The velocity of a curve of a marked diagram in the plane has period `2π`. -/
theorem deriv_add_int_mul
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n) (i : Fin n)
    (s : ℝ) (m : ℤ) :
    deriv (D i) (s + m * (2 * Real.pi)) = deriv (D i) s := by
  rw [← deriv_comp_add_const (D i) (m * (2 * Real.pi)) s]
  exact congrArg (fun f => deriv f s) (funext fun u => (D.periodic i).int_mul m u)

/-- The reading of a vertex depends only on the two points of the circles. -/
theorem passesOver_add_int_mul
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n) (i j : Fin n)
    (s t : ℝ) (m m' : ℤ) :
    D.PassesOver i (s + m * (2 * Real.pi)) j (t + m' * (2 * Real.pi)) ↔ D.PassesOver i s j t := by
  unfold PassesOver
  rw [deriv_add_int_mul, deriv_add_int_mul,
    D.aheadSign_eq_of_sameParam (i := i) (j := i) (s := s + m * (2 * Real.pi)) (t := s)
      ⟨rfl, m, by ring⟩,
    D.aheadSign_eq_of_sameParam (i := j) (j := j) (s := t + m' * (2 * Real.pi)) (t := t)
      ⟨rfl, m', by ring⟩]

/-- At a vertex at most one of the two branches passes over the other. -/
theorem PassesOver.not_swap
    {D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n} {i j : Fin n}
    {s t : ℝ}
    (h : D.PassesOver i s j t) : ¬ D.PassesOver j t i s := by
  unfold PassesOver at h ⊢
  rw [planeDet_swap (D.aheadSign i s • deriv (D i) s)]
  linarith

/-- The set of vertices at which a component passes over another, for a renumbered diagram. -/
theorem overPoints_reindex
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n')
    (e : Fin n ≃ Fin n') (i j : Fin n) :
    (D.reindex e).overPoints i j = D.overPoints (e i) (e j) :=
  rfl

/-! ### Reversed components and isotopies -/

/-- At a parameter of a vertex, the half-branch which bounds the marked corner is the same in
the diagram with reversed directions. -/
theorem reorient_aheadSign_smul_deriv
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n)
    (ε : Fin n → Bool)
    {i j : Fin n} {s u : ℝ} (h : D i (PlaneDiagram.flipParam (ε i) s) = D j u)
    (hne : ¬ SameParam i j (PlaneDiagram.flipParam (ε i) s) u) :
    (D.reorient ε).aheadSign i s • deriv (D.reorient ε i) s =
      D.aheadSign i (PlaneDiagram.flipParam (ε i) s) •
        deriv (D i) (PlaneDiagram.flipParam (ε i) s) := by
  have hA : (D.reorient ε).IsAhead i s ↔
      (D.IsAhead i (PlaneDiagram.flipParam (ε i) s) ↔ ε i = false) :=
    and_iff_right ⟨j, u, h, hne⟩
  have hfun : D.reorient ε i = fun t => D i (PlaneDiagram.flipParam (ε i) t) := rfl
  rw [hfun]
  unfold aheadSign
  cases hε : ε i
  · rw [hε] at hA
    have hd : (fun t => D i (PlaneDiagram.flipParam false t)) = D i := rfl
    rw [hd]
    have hA' : (D.reorient ε).IsAhead i s ↔ D.IsAhead i s := by
      rw [hA]
      exact ⟨fun h' => h'.2 rfl, fun h' => ⟨fun _ => rfl, fun _ => h'⟩⟩
    by_cases h1 : D.IsAhead i s
    · rw [if_pos (hA'.2 h1)]
      exact congrArg (· • deriv (D i) s) (if_pos h1).symm
    · rw [if_neg fun h2 => h1 (hA'.1 h2)]
      exact congrArg (· • deriv (D i) s) (if_neg h1).symm
  · rw [hε] at hA
    have hd : (fun t => D i (PlaneDiagram.flipParam true t)) = fun t => D i (-t) := rfl
    have hflip : PlaneDiagram.flipParam true s = -s := rfl
    rw [hd, hflip, deriv_comp_neg]
    rw [hflip] at hA
    have hA' : (D.reorient ε).IsAhead i s ↔ ¬ D.IsAhead i (-s) := by
      rw [hA]
      exact ⟨fun h' h2 => Bool.noConfusion (h'.1 h2), fun h' => ⟨fun h2 => absurd h2 h',
        fun h2 => Bool.noConfusion h2⟩⟩
    by_cases h1 : D.IsAhead i (-s)
    · rw [if_neg fun h2 => hA'.1 h2 h1, if_pos h1]
      simp
    · rw [if_pos (hA'.2 h1), if_neg h1]
      simp

/-- Reversing the direction of some components does not change the set of vertices at which a
component passes over another. -/
theorem overPoints_reorient
    (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n)
    (ε : Fin n → Bool) {i j : Fin n}
    (hij : i ≠ j) : (D.reorient ε).overPoints i j = D.overPoints i j := by
  have hflip : ∀ (b : Bool) (t : ℝ),
      PlaneDiagram.flipParam b (PlaneDiagram.flipParam b t) = t := by
    intro b t
    cases b <;> simp [PlaneDiagram.flipParam]
  have hji : j ≠ i := fun h => hij h.symm
  have key : ∀ s t, D i (PlaneDiagram.flipParam (ε i) s) = D j (PlaneDiagram.flipParam (ε j) t) →
      ((D.reorient ε).PassesOver i s j t ↔
        D.PassesOver i (PlaneDiagram.flipParam (ε i) s) j (PlaneDiagram.flipParam (ε j) t)) := by
    intro s t h
    unfold PassesOver
    rw [reorient_aheadSign_smul_deriv D ε h fun hs => hij hs.1,
      reorient_aheadSign_smul_deriv D ε h.symm fun hs => hji hs.1]
  ext x
  constructor
  · rintro ⟨s, t, hs, ht, h⟩
    exact ⟨_, _, hs, ht, (key s t (hs.trans ht.symm)).1 h⟩
  · rintro ⟨s, t, hs, ht, h⟩
    have hs' : D i (PlaneDiagram.flipParam (ε i) (PlaneDiagram.flipParam (ε i) s)) = x := by
      rw [hflip]
      exact hs
    have ht' : D j (PlaneDiagram.flipParam (ε j) (PlaneDiagram.flipParam (ε j) t)) = x := by
      rw [hflip]
      exact ht
    refine ⟨PlaneDiagram.flipParam (ε i) s, PlaneDiagram.flipParam (ε j) t, hs', ht',
      (key _ _ (hs'.trans ht'.symm)).2 ?_⟩
    rw [hflip, hflip]
    exact h

/-- If the curves of `Z` are the images, under a differentiable map `g` of the plane which keeps
the sense of rotation, of the curves of `X` with changed parameters, and the marks correspond,
then the vertices are read in the same way in both diagrams. -/
theorem passesOver_image_iff
    {X Z : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n}
    {φ : Fin n → ℝ → ℝ}
    (hφ : ∀ i, IsCircleReparam (φ i)) {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hgd : Differentiable ℝ g)
    (hpos : ∀ x, 0 < jacobian g x) (hZ : ∀ i t, Z i t = g (X i (φ i t)))
    (hmark : ∀ i t, Z.IsAhead i t ↔ X.IsAhead i (φ i t)) {i j : Fin n} {s t : ℝ}
    (h : X i (φ i s) = X j (φ j t)) :
    Z.PassesOver i s j t ↔ X.PassesOver i (φ i s) j (φ j t) := by
  have hderiv : ∀ k u, deriv (Z k) u =
      deriv (φ k) u • fderiv ℝ g (X k (φ k u)) (deriv (X k) (φ k u)) := by
    intro k u
    have hfun : Z k = fun v => g (X k (φ k v)) := funext (hZ k)
    have h1 : HasDerivAt (fun v => X k (φ k v)) (deriv (φ k) u • deriv (X k) (φ k u)) u :=
      HasDerivAt.scomp u (X.differentiable_apply k (φ k u)).hasDerivAt
        (((hφ k).1.differentiable (by simp)) u).hasDerivAt
    have h2 := ((hgd _).hasFDerivAt.comp_hasDerivAt u h1).deriv
    rw [ContinuousLinearMap.map_smul] at h2
    rw [hfun]
    exact h2
  have hsign : ∀ k u, Z.aheadSign k u = X.aheadSign k (φ k u) := by
    intro k u
    unfold aheadSign
    by_cases h1 : X.IsAhead k (φ k u)
    · rw [if_pos h1, if_pos ((hmark k u).2 h1)]
    · rw [if_neg h1, if_neg fun h2 => h1 ((hmark k u).1 h2)]
  unfold PassesOver
  rw [hderiv, hderiv, hsign, hsign, ← h, smul_smul, smul_smul, ← ContinuousLinearMap.map_smul,
    ← ContinuousLinearMap.map_smul, planeDet_map, planeDet_smul_smul, planeDet_smul_smul]
  have e1 : planeDet (fderiv ℝ g (X i (φ i s)) (EuclideanSpace.single 0 1))
      (fderiv ℝ g (X i (φ i s)) (EuclideanSpace.single 1 1)) *
      (X.aheadSign i (φ i s) * deriv (φ i) s * (X.aheadSign j (φ j t) * deriv (φ j) t) *
        planeDet (deriv (X i) (φ i s)) (deriv (X j) (φ j t))) =
      (jacobian g (X i (φ i s)) * (deriv (φ i) s * deriv (φ j) t)) *
        (X.aheadSign i (φ i s) * X.aheadSign j (φ j t) *
          planeDet (deriv (X i) (φ i s)) (deriv (X j) (φ j t))) := by
    unfold jacobian
    ring
  rw [e1]
  exact mul_pos_iff_of_pos_left (mul_pos (hpos _) (mul_pos ((hφ i).2.2 _) ((hφ j).2.2 _)))

/-- **Isotopies.**  An isotopy of the plane carries the vertices at which a component passes
over another onto the vertices at which the corresponding component passes over the other
corresponding component. -/
theorem IsotopicVia.exists_overPoints_eq_image
    {X : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n}
    {Y : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n'}
    {e : Fin n ≃ Fin n'} (h : X.IsotopicVia e Y)
    {i j : Fin n} (hij : i ≠ j) :
    ∃ g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), Function.Injective g ∧
      Y.overPoints (e i) (e j) = g '' X.overPoints i j := by
  obtain ⟨ε, φ, hφ, ⟨-, -, ψ, hψ, hψ0, hψ1⟩, hmark⟩ := h
  have hZ : ∀ i t, (Y.reindex e).reorient ε i t = ψ 1 (X i (φ i t)) := fun i t =>
    (congrFun hψ1 (i, t)).symm
  have key := fun (s t : ℝ) (hx : X i (φ i s) = X j (φ j t)) =>
    passesOver_image_iff hφ ((ψ 1).contDiff.differentiable (by simp))
      (fun x => planeDet_fderiv_isotopy_pos ψ hψ hψ0 1 x) hZ hmark hx
  refine ⟨ψ 1, (ψ 1).injective, ?_⟩
  rw [← overPoints_reindex, ← overPoints_reorient _ ε hij]
  ext x
  constructor
  · rintro ⟨s, t, hs, ht, hp⟩
    rw [hZ] at hs ht
    have hx : X i (φ i s) = X j (φ j t) := (ψ 1).injective (hs.trans ht.symm)
    exact ⟨X i (φ i s), ⟨φ i s, φ j t, rfl, hx.symm, (key s t hx).1 hp⟩, hs⟩
  · rintro ⟨y, ⟨s₀, t₀, hs, ht, hp⟩, rfl⟩
    obtain ⟨s, rfl⟩ := (hφ i).surjective s₀
    obtain ⟨t, rfl⟩ := (hφ j).surjective t₀
    have hx : X i (φ i s) = X j (φ j t) := hs.trans ht.symm
    exact ⟨s, t, by rw [hZ, hs], by rw [hZ, ht], (key s t hx).2 hp⟩

/-! ### Discs -/

section Disc

variable {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))}

/-- The closed disc of a disc chart of the plane is closed. -/
theorem IsDiscChart.isClosed_disc (he : IsDiscChart 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e) :
    IsClosed (disc e) :=
  ((isCompact_closedBall 0 1).image_of_continuousOn (e.continuousOn_symm.mono he.2.2)).isClosed

/-- **Charts of either handedness.**  A disc chart of the plane reads all the vertices in its
disc as they are read in the plane itself, or it exchanges upper and lower at all of them. -/
theorem IsDiscChart.overIn_iff_passesOver (he : IsDiscChart 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) e) :
    (∀ (n : ℕ) (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n)
        (i j : Fin n) (s t : ℝ), D i s = D j t →
        D i s ∈ disc e → (D.OverIn e i s j t ↔ D.PassesOver i s j t)) ∨
      ∀ (n : ℕ) (D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n)
          (i j : Fin n) (s t : ℝ), D i s = D j t →
        D i s ∈ disc e → (D.OverIn e i s j t ↔ D.PassesOver j t i s) := by
  have hsub : disc e ⊆ e.source := by
    rintro x ⟨y, hy, rfl⟩
    exact e.map_target (he.2.2 hy)
  rcases jacobian_pos_or_neg_of_contMDiffOn he.1 he.2.1 he.2.2 with hJ | hJ
  · left
    intro n D i j s t h hd
    unfold OverIn markedDir PassesOver
    rw [planeDet_chart he.1 h (hsub hd)]
    exact mul_pos_iff_of_pos_left (hJ _ hd)
  · right
    intro n D i j s t h hd
    unfold OverIn markedDir PassesOver
    rw [planeDet_chart he.1 h (hsub hd),
      planeDet_swap (D.aheadSign i s • deriv (D i) s) (D.aheadSign j t • deriv (D j) t)]
    have hneg := hJ _ hd
    generalize planeDet (D.aheadSign i s • deriv (D i) s) (D.aheadSign j t • deriv (D j) t) = d
    constructor
    · intro hpos
      by_contra hcon
      have h1 : 0 ≤ d := by linarith
      have h2 := mul_nonpos_of_nonpos_of_nonneg hneg.le h1
      linarith
    · intro hpos
      exact mul_pos_of_neg_of_neg hneg (by linarith)

/-- Two diagrams which differ only at points of the circles which both map into a closed set
`K` have the same vertices outside `K`, read in the same way: one inclusion. -/
theorem overPoints_diff_subset
    {X Y : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsClosed K)
    {p : Fin n → ℝ → Prop}
    (hout : ∀ l u, ¬ p l u → Y l u = X l u ∧ (Y.IsAhead l u ↔ X.IsAhead l u))
    (hX : ∀ l u, p l u → X l u ∈ K) (k l : Fin n) :
    X.overPoints k l \ K ⊆ Y.overPoints k l \ K := by
  have key : ∀ m u, X m u ∉ K → Y m u = X m u ∧
      Y.aheadSign m u • deriv (Y m) u = X.aheadSign m u • deriv (X m) u := by
    intro m u hu
    have h1 := hout m u fun hp => hu (hX m u hp)
    have hopen : ∀ᶠ v in nhds u, X m v ∉ K :=
      (X.differentiable_apply m).continuous.continuousAt.eventually (hK.isOpen_compl.mem_nhds hu)
    have hev : Y m =ᶠ[nhds u] X m := by
      filter_upwards [hopen] with v hv
      exact (hout m v fun hp => hv (hX m v hp)).1
    have hs : Y.aheadSign m u = X.aheadSign m u := by
      unfold aheadSign
      by_cases h2 : X.IsAhead m u
      · rw [if_pos h2, if_pos (h1.2.2 h2)]
      · rw [if_neg h2, if_neg fun h3 => h2 (h1.2.1 h3)]
    exact ⟨h1.1, by rw [hs, hev.deriv_eq]⟩
  rintro x ⟨⟨u, v, hu, hv, hp⟩, hx⟩
  have hu' : X k u ∉ K := hu ▸ hx
  have hv' : X l v ∉ K := hv ▸ hx
  refine ⟨⟨u, v, (key k u hu').1.trans hu, (key l v hv').1.trans hv, ?_⟩, hx⟩
  unfold PassesOver at hp ⊢
  rw [(key k u hu').2, (key l v hv').2]
  exact hp

/-- Two diagrams which differ only at points of the circles which both map into a closed set
`K` have the same vertices outside `K`, read in the same way. -/
theorem overPoints_diff_eq
    {X Y : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n}
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsClosed K)
    {p : Fin n → ℝ → Prop}
    (hout : ∀ l u, ¬ p l u → Y l u = X l u ∧ (Y.IsAhead l u ↔ X.IsAhead l u))
    (hX : ∀ l u, p l u → X l u ∈ K) (hY : ∀ l u, p l u → Y l u ∈ K) (k l : Fin n) :
    X.overPoints k l \ K = Y.overPoints k l \ K :=
  Set.Subset.antisymm (overPoints_diff_subset hK hout hX k l)
    (overPoints_diff_subset hK (fun m u hp => ⟨(hout m u hp).1.symm, (hout m u hp).2.symm⟩)
      hY k l)

/-- Two sets which agree outside a set `K` and meet `K` in finite sets whose numbers of elements
have the same parity have numbers of elements of the same parity. -/
theorem ncard_mod_two_eq_of_diff_eq {α : Type*} {S S' K : Set α} (h : S \ K = S' \ K)
    (hf : (S ∩ K).Finite) (hf' : (S' ∩ K).Finite)
    (hpar : (S ∩ K).ncard % 2 = (S' ∩ K).ncard % 2) : S.ncard % 2 = S'.ncard % 2 := by
  by_cases hR : (S \ K).Finite
  · have hS : S.Finite := by
      rw [← Set.sdiff_union_inter S K]
      exact hR.union hf
    have hS' : S'.Finite := by
      rw [← Set.sdiff_union_inter S' K]
      exact (h ▸ hR).union hf'
    have e1 := Set.ncard_inter_add_ncard_sdiff_eq_ncard S K hS
    have e2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard S' K hS'
    rw [h] at e1
    omega
  · have hS : S.Infinite := fun hfin => hR (hfin.subset Set.sdiff_subset)
    have hS' : S'.Infinite := fun hfin => hR (h ▸ hfin.subset Set.sdiff_subset)
    rw [hS.ncard, hS'.ncard]

end Disc

/-! ### Arcs in a disc -/

section Arcs

variable {T : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n}
  {R : Fin n → ℝ → Fin n → ℝ → Prop} {K : Set (EuclideanSpace ℝ (Fin 2))}

/-- The common points of the `c`-th and the `d`-th curve at which a relation `R` between their
two branches holds; for `R = T.PassesOver` these are the vertices at which the `c`-th component
passes over the `d`-th. -/
def pointsOf (T : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n)
    (R : Fin n → ℝ → Fin n → ℝ → Prop)
    (c d : Fin n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ s t, T c s = x ∧ T d t = x ∧ R c s d t}

/-- The vertices at which the `c`-th component passes over the `d`-th are the common points of
the `d`-th and the `c`-th curve at which the second branch passes over the first. -/
theorem overPoints_eq_pointsOf_swap
    (T : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n) (c d : Fin n) :
    T.overPoints c d = T.pointsOf (fun a s b t => T.PassesOver b t a s) d c := by
  ext x
  constructor
  · rintro ⟨s, t, hs, ht, h⟩
    exact ⟨t, s, ht, hs, h⟩
  · rintro ⟨t, s, ht, hs, h⟩
    exact ⟨s, t, hs, ht, h⟩

/-- A common point of two arcs, given by parameters of their circles, is given by a pair of
parameters of the arcs, and a relation which depends only on the points of the circles can be
read at this pair. -/
theorem exists_mem_arcMeet
    (T : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n)
    (hshift : ∀ a s b t (m m' : ℤ),
      R a (s + m * (2 * Real.pi)) b (t + m' * (2 * Real.pi)) ↔ R a s b t)
    {c₁ c₂ : Fin n} {α β α' β' : ℝ} {c d : Fin n} {u v : ℝ}
    (hu : PlaneDiagram.OnArc c₁ α β c u) (hv : PlaneDiagram.OnArc c₂ α' β' d v)
    (h : T c u = T d v) :
    c = c₁ ∧ d = c₂ ∧ ∃ w ∈ T.arcMeet c₁ α β c₂ α' β', T c₁ w.1 = T c u ∧
      (R c₁ w.1 c₂ w.2 ↔ R c u d v) ∧ (R c₂ w.2 c₁ w.1 ↔ R d v c u) := by
  obtain ⟨rfl, m, hm⟩ := hu
  obtain ⟨rfl, m', hm'⟩ := hv
  refine ⟨rfl, rfl, (u + m * (2 * Real.pi), v + m' * (2 * Real.pi)), ⟨hm, hm', ?_⟩,
    (T.periodic _).int_mul m u, hshift _ _ _ _ m m', hshift _ _ _ _ m' m⟩
  show T _ (u + m * (2 * Real.pi)) = T _ (v + m' * (2 * Real.pi))
  rw [(T.periodic _).int_mul m u, (T.periodic _).int_mul m' v]
  exact h

/-- If a set `K` contains of the diagram exactly two arcs, and the two arcs are disjoint, then
no two different components have a common point in `K`. -/
theorem pointsOf_inter_eq_empty
    (hshift : ∀ a s b t (m m' : ℤ),
      R a (s + m * (2 * Real.pi)) b (t + m' * (2 * Real.pi)) ↔ R a s b t)
    {i j : Fin n} {a b a' b' : ℝ}
    (hTd : ∀ m u, T m u ∈ K ↔ PlaneDiagram.OnArc i a b m u ∨ PlaneDiagram.OnArc j a' b' m u)
    (hm : T.arcMeet i a b j a' b' = ∅) {c d : Fin n} (hcd : c ≠ d) :
    T.pointsOf R c d ∩ K = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro x ⟨⟨u, v, hu, hv, -⟩, hx⟩
  rcases (hTd c u).1 (hu ▸ hx) with h1 | h1 <;> rcases (hTd d v).1 (hv ▸ hx) with h2 | h2
  · exact hcd (h1.1.trans h2.1.symm)
  · obtain ⟨-, -, w, hw, -⟩ := T.exists_mem_arcMeet hshift h1 h2 (hu.trans hv.symm)
    rw [hm] at hw
    exact hw
  · obtain ⟨-, -, w, hw, -⟩ := T.exists_mem_arcMeet hshift h2 h1 (hv.trans hu.symm)
    rw [hm] at hw
    exact hw
  · exact hcd (h1.1.trans h2.1.symm)

/-- If a set `K` contains of the diagram exactly two arcs without double points, which meet in
exactly two points, and a relation `R` which holds in one direction only holds at both, then for
two different components the number of their common points in `K` at which `R` holds is even. -/
theorem ncard_pointsOf_inter_of_pair
    (hshift : ∀ a s b t (m m' : ℤ),
      R a (s + m * (2 * Real.pi)) b (t + m' * (2 * Real.pi)) ↔ R a s b t)
    (hasymm : ∀ a s b t, R a s b t → ¬ R b t a s) {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ}
    (hTd : ∀ m u, T m u ∈ K ↔ PlaneDiagram.OnArc i a b m u ∨ PlaneDiagram.OnArc j a' b' m u)
    (hsi : T.arcSelfMeet i a b = ∅) (hsj : T.arcSelfMeet j a' b' = ∅)
    (hm : T.arcMeet i a b j a' b' = {p, q}) (hpq : p ≠ q) (rp : R i p.1 j p.2)
    (rq : R i q.1 j q.2) {c d : Fin n} (hcd : c ≠ d) :
    (T.pointsOf R c d ∩ K).Finite ∧ (T.pointsOf R c d ∩ K).ncard % 2 = 0 := by
  have hp : p ∈ T.arcMeet i a b j a' b' := by
    rw [hm]
    exact Set.mem_insert p _
  have hq : q ∈ T.arcMeet i a b j a' b' := by
    rw [hm]
    exact Set.mem_insert_of_mem p rfl
  have hP : T i p.1 ∈ K := (hTd i p.1).2 (Or.inl ⟨rfl, 0, by simpa using hp.1⟩)
  have hQ : T i q.1 ∈ K := (hTd i q.1).2 (Or.inl ⟨rfl, 0, by simpa using hq.1⟩)
  have hne : T i p.1 ≠ T i q.1 := by
    intro heq
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
      have h3 : (p.2, q.2) ∈ T.arcSelfMeet j a' b' :=
        ⟨hp.2.1, hq.2.1, h2, hp.2.2.symm.trans (heq.trans hq.2.2)⟩
      rw [hsj] at h3
      exact h3
    · have h3 : (p.1, q.1) ∈ T.arcSelfMeet i a b := ⟨hp.1, hq.1, h1, heq⟩
      rw [hsi] at h3
      exact h3
  have key : ∀ x, x ∈ T.pointsOf R c d ∩ K → c = i ∧ d = j ∧ (x = T i p.1 ∨ x = T i q.1) := by
    rintro x ⟨⟨u, v, hu, hv, hr⟩, hx⟩
    rcases (hTd c u).1 (hu ▸ hx) with h1 | h1 <;> rcases (hTd d v).1 (hv ▸ hx) with h2 | h2
    · exact absurd (h1.1.trans h2.1.symm) hcd
    · obtain ⟨e1, e2, w, hw, hwx, -, -⟩ := T.exists_mem_arcMeet hshift h1 h2 (hu.trans hv.symm)
      rw [hm] at hw
      refine ⟨e1, e2, ?_⟩
      rcases hw with rfl | rfl
      · exact Or.inl (hwx.trans hu).symm
      · exact Or.inr (hwx.trans hu).symm
    · obtain ⟨-, -, w, hw, -, -, hiff⟩ :=
        T.exists_mem_arcMeet hshift h2 h1 (hv.trans hu.symm)
      rw [hm] at hw
      rcases hw with rfl | rfl
      · exact absurd (hiff.2 hr) (hasymm _ _ _ _ rp)
      · exact absurd (hiff.2 hr) (hasymm _ _ _ _ rq)
    · exact absurd (h1.1.trans h2.1.symm) hcd
  by_cases hc : c = i ∧ d = j
  · have hS : T.pointsOf R c d ∩ K = {T i p.1, T i q.1} := by
      ext x
      constructor
      · intro hx
        rcases (key x hx).2.2 with h | h
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl)
        · exact ⟨⟨p.1, p.2, by rw [hc.1], by rw [hc.2]; exact hp.2.2.symm,
            by rw [hc.1, hc.2]; exact rp⟩, hP⟩
        · exact ⟨⟨q.1, q.2, by rw [hc.1], by rw [hc.2]; exact hq.2.2.symm,
            by rw [hc.1, hc.2]; exact rq⟩, hQ⟩
    rw [hS]
    exact ⟨Set.toFinite _, by rw [Set.ncard_pair hne]⟩
  · have hS : T.pointsOf R c d ∩ K = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun x hx => hc ⟨(key x hx).1, (key x hx).2.1⟩
    rw [hS]
    exact ⟨Set.finite_empty, by rw [Set.ncard_empty]⟩

/-- If a set `K` contains of the diagram exactly three arcs without double points, which meet
pairwise in exactly one point, and a relation `R` which holds in one direction only holds from
the first arc to the other two and from the second to the third, then for two different
components their common points in `K` at which `R` holds are counted by the three vertices:
they are the images, under an injective map, of those of the three pairs of arcs which belong to
the two components in this order. -/
theorem exists_pointsOf_inter_eq_image
    (hshift : ∀ a s b t (m m' : ℤ),
      R a (s + m * (2 * Real.pi)) b (t + m' * (2 * Real.pi)) ↔ R a s b t)
    (hasymm : ∀ a s b t, R a s b t → ¬ R b t a s) {i j k : Fin n} {a b a' b' a'' b'' : ℝ}
    {x y z : ℝ × ℝ}
    (hTd : ∀ m u, T m u ∈ K ↔ PlaneDiagram.OnArc i a b m u ∨ PlaneDiagram.OnArc j a' b' m u ∨
      PlaneDiagram.OnArc k a'' b'' m u)
    (hsi : T.arcSelfMeet i a b = ∅) (hsj : T.arcSelfMeet j a' b' = ∅)
    (hsk : T.arcSelfMeet k a'' b'' = ∅) (hx : T.arcMeet i a b j a' b' = {x})
    (hy : T.arcMeet i a b k a'' b'' = {y}) (hz : T.arcMeet j a' b' k a'' b'' = {z})
    (nx : ¬ SameParam i j x.1 x.2) (ny : ¬ SameParam i k y.1 y.2)
    (nz : ¬ SameParam j k z.1 z.2) (rx : R i x.1 j x.2) (ry : R i y.1 k y.2)
    (rz : R j z.1 k z.2) {c d : Fin n} (hcd : c ≠ d) :
    ∃ pt : Fin 3 → EuclideanSpace ℝ (Fin 2), Function.Injective pt ∧ T.pointsOf R c d ∩ K =
      pt '' {w | (w = 0 ∧ c = i ∧ d = j) ∨ (w = 1 ∧ c = i ∧ d = k) ∨ (w = 2 ∧ c = j ∧ d = k)} := by
  have mx : x ∈ T.arcMeet i a b j a' b' := hx ▸ Set.mem_singleton x
  have my : y ∈ T.arcMeet i a b k a'' b'' := hy ▸ Set.mem_singleton y
  have mz : z ∈ T.arcMeet j a' b' k a'' b'' := hz ▸ Set.mem_singleton z
  have h01 : T i x.1 ≠ T i y.1 := by
    intro heq
    have e1 : x.1 = y.1 := by
      by_contra hne
      have h3 : (x.1, y.1) ∈ T.arcSelfMeet i a b := ⟨mx.1, my.1, hne, heq⟩
      rw [hsi] at h3
      exact h3
    have h2 : T j x.2 = T k y.2 := mx.2.2.symm.trans (heq.trans my.2.2)
    rcases T.no_triple mx.2.2 h2 with h | h | h
    · exact nx h
    · have h3 : (x.2, y.2) ∈ T.arcMeet j a' b' k a'' b'' := ⟨mx.2.1, my.2.1, h2⟩
      rw [hz] at h3
      obtain rfl : (x.2, y.2) = z := h3
      exact nz h
    · rw [e1] at h
      exact ny h
  have h02 : T i x.1 ≠ T j z.1 := by
    intro heq
    have e1 : x.2 = z.1 := by
      by_contra hne
      have h3 : (x.2, z.1) ∈ T.arcSelfMeet j a' b' := ⟨mx.2.1, mz.1, hne, mx.2.2.symm.trans heq⟩
      rw [hsj] at h3
      exact h3
    have h2 : T j x.2 = T k z.2 := mx.2.2.symm.trans (heq.trans mz.2.2)
    rcases T.no_triple mx.2.2 h2 with h | h | h
    · exact nx h
    · rw [e1] at h
      exact nz h
    · have h3 : (x.1, z.2) ∈ T.arcMeet i a b k a'' b'' := ⟨mx.1, mz.2.1, heq.trans mz.2.2⟩
      rw [hy] at h3
      obtain rfl : (x.1, z.2) = y := h3
      exact ny h
  have h12 : T i y.1 ≠ T j z.1 := by
    intro heq
    have e1 : y.2 = z.2 := by
      by_contra hne
      have h3 : (y.2, z.2) ∈ T.arcSelfMeet k a'' b'' :=
        ⟨my.2.1, mz.2.1, hne, my.2.2.symm.trans (heq.trans mz.2.2)⟩
      rw [hsk] at h3
      exact h3
    rcases T.no_triple heq mz.2.2 with h | h | h
    · have h3 : (y.1, z.1) ∈ T.arcMeet i a b j a' b' := ⟨my.1, mz.1, heq⟩
      rw [hx] at h3
      obtain rfl : (y.1, z.1) = x := h3
      exact nx h
    · exact nz h
    · rw [← e1] at h
      exact ny h
  refine ⟨![T i x.1, T i y.1, T j z.1], ?_, ?_⟩
  · intro w w' hww
    fin_cases w <;> fin_cases w' <;>
      first
      | rfl
      | exact absurd hww h01
      | exact absurd hww.symm h01
      | exact absurd hww h02
      | exact absurd hww.symm h02
      | exact absurd hww h12
      | exact absurd hww.symm h12
  · ext p
    constructor
    · rintro ⟨⟨u, v, hu, hv, hr⟩, hp⟩
      rcases (hTd c u).1 (hu ▸ hp) with h1 | h1 | h1 <;>
        rcases (hTd d v).1 (hv ▸ hp) with h2 | h2 | h2
      · exact absurd (h1.1.trans h2.1.symm) hcd
      · obtain ⟨e1, e2, w, hw, hwx, -, -⟩ :=
          T.exists_mem_arcMeet hshift h1 h2 (hu.trans hv.symm)
        rw [hx] at hw
        obtain rfl : w = x := hw
        exact ⟨0, Or.inl ⟨rfl, e1, e2⟩, hwx.trans hu⟩
      · obtain ⟨e1, e2, w, hw, hwx, -, -⟩ :=
          T.exists_mem_arcMeet hshift h1 h2 (hu.trans hv.symm)
        rw [hy] at hw
        obtain rfl : w = y := hw
        exact ⟨1, Or.inr (Or.inl ⟨rfl, e1, e2⟩), hwx.trans hu⟩
      · obtain ⟨-, -, w, hw, -, -, hiff⟩ :=
          T.exists_mem_arcMeet hshift h2 h1 (hv.trans hu.symm)
        rw [hx] at hw
        obtain rfl : w = x := hw
        exact absurd (hiff.2 hr) (hasymm _ _ _ _ rx)
      · exact absurd (h1.1.trans h2.1.symm) hcd
      · obtain ⟨e1, e2, w, hw, hwx, -, -⟩ :=
          T.exists_mem_arcMeet hshift h1 h2 (hu.trans hv.symm)
        rw [hz] at hw
        obtain rfl : w = z := hw
        exact ⟨2, Or.inr (Or.inr ⟨rfl, e1, e2⟩), hwx.trans hu⟩
      · obtain ⟨-, -, w, hw, -, -, hiff⟩ :=
          T.exists_mem_arcMeet hshift h2 h1 (hv.trans hu.symm)
        rw [hy] at hw
        obtain rfl : w = y := hw
        exact absurd (hiff.2 hr) (hasymm _ _ _ _ ry)
      · obtain ⟨-, -, w, hw, -, -, hiff⟩ :=
          T.exists_mem_arcMeet hshift h2 h1 (hv.trans hu.symm)
        rw [hz] at hw
        obtain rfl : w = z := hw
        exact absurd (hiff.2 hr) (hasymm _ _ _ _ rz)
      · exact absurd (h1.1.trans h2.1.symm) hcd
    · rintro ⟨w, hw, rfl⟩
      rcases hw with ⟨rfl, e1, e2⟩ | ⟨rfl, e1, e2⟩ | ⟨rfl, e1, e2⟩
      · exact ⟨⟨x.1, x.2, by rw [e1]; rfl, by rw [e2]; exact mx.2.2.symm, by rw [e1, e2]; exact rx⟩,
          (hTd i x.1).2 (Or.inl ⟨rfl, 0, by simpa using mx.1⟩)⟩
      · exact ⟨⟨y.1, y.2, by rw [e1]; rfl, by rw [e2]; exact my.2.2.symm, by rw [e1, e2]; exact ry⟩,
          (hTd i y.1).2 (Or.inl ⟨rfl, 0, by simpa using my.1⟩)⟩
      · exact ⟨⟨z.1, z.2, by rw [e1]; rfl, by rw [e2]; exact mz.2.2.symm, by rw [e1, e2]; exact rz⟩,
          (hTd j z.1).2 (Or.inr (Or.inl ⟨rfl, 0, by simpa using mz.1⟩))⟩

end Arcs

/-! ### The three moves -/

/-- A first move does not change the vertices at which a component passes over another. -/
theorem IsMove1.overPoints_eq
    {X Y : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n}
    (h : X.IsMove1 Y) {c d : Fin n}
    (hcd : c ≠ d) : Y.overPoints c d = X.overPoints c d := by
  have key : ∀ {X Y : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n}
      {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))} {i : Fin n}
      {a b s t : ℝ}, X.AddsKink Y e i a b s t → Y.overPoints c d = X.overPoints c d := by
    intro X Y e i a b s t h
    obtain ⟨he, hout, hXd, hYd, -, -⟩ := h
    have hdiff := overPoints_diff_eq he.isClosed_disc hout
      (fun m u hp => (hXd m u).2 hp.onArc) (fun m u hp => (hYd m u).2 hp.onArc) c d
    have hin : ∀ T : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n,
        (∀ m u, T m u ∈ disc e ↔ PlaneDiagram.OnArc i a b m u) →
        T.overPoints c d ∩ disc e = ∅ := by
      intro T hT
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro x ⟨⟨u, v, hu, hv, -⟩, hx⟩
      exact hcd (((hT c u).1 (hu ▸ hx)).1.trans ((hT d v).1 (hv ▸ hx)).1.symm)
    rw [← Set.sdiff_union_inter (Y.overPoints c d) (disc e),
      ← Set.sdiff_union_inter (X.overPoints c d) (disc e), hin Y hYd, hin X hXd, hdiff]
  rcases h with ⟨e, i, a, b, s, t, h⟩ | ⟨e, i, a, b, s, t, h⟩
  · exact key h
  · exact (key h).symm

/-- A second move keeps the parity of the number of vertices at which a component passes over
another: it creates or removes two vertices at which the same component passes over. -/
theorem IsMove2.ncard_overPoints_mod_two
    {X Y : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n}
    (h : X.IsMove2 Y)
    {c d : Fin n} (hcd : c ≠ d) :
    (Y.overPoints c d).ncard % 2 = (X.overPoints c d).ncard % 2 := by
  have key : ∀ {X Y : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n}
      {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))}
      {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ}, X.AddsBigon Y e i j a b a' b' p q →
      (Y.overPoints c d).ncard % 2 = (X.overPoints c d).ncard % 2 := by
    intro X Y e i j a b a' b' p q h
    obtain ⟨he, hout, hXd, hYd, -, -, hXm, hYsi, hYsj, hYm, hpq, op, oq⟩ := h
    have hdiff := overPoints_diff_eq he.isClosed_disc
      (p := fun m u => PlaneDiagram.InArc i a b m u ∨ PlaneDiagram.InArc j a' b' m u)
      (fun m u hp => hout m u (fun h1 => hp (Or.inl h1)) fun h2 => hp (Or.inr h2))
      (fun m u hp => (hXd m u).2 (hp.imp PlaneDiagram.InArc.onArc PlaneDiagram.InArc.onArc))
      (fun m u hp => (hYd m u).2 (hp.imp PlaneDiagram.InArc.onArc PlaneDiagram.InArc.onArc)) c d
    have hXin : X.overPoints c d ∩ disc e = ∅ :=
      pointsOf_inter_eq_empty (R := X.PassesOver)
        (fun a s b t m m' => X.passesOver_add_int_mul a b s t m m') hXd hXm hcd
    have hp : p ∈ Y.arcMeet i a b j a' b' := by
      rw [hYm]
      exact Set.mem_insert p _
    have hq : q ∈ Y.arcMeet i a b j a' b' := by
      rw [hYm]
      exact Set.mem_insert_of_mem p rfl
    have dP : Y i p.1 ∈ disc e := (hYd i p.1).2 (Or.inl ⟨rfl, 0, by simpa using hp.1⟩)
    have dQ : Y i q.1 ∈ disc e := (hYd i q.1).2 (Or.inl ⟨rfl, 0, by simpa using hq.1⟩)
    have hYin : (Y.overPoints c d ∩ disc e).Finite ∧
        (Y.overPoints c d ∩ disc e).ncard % 2 = 0 := by
      rcases he.overIn_iff_passesOver with hO | hO
      · exact ncard_pointsOf_inter_of_pair (R := Y.PassesOver)
          (fun a s b t m m' => Y.passesOver_add_int_mul a b s t m m')
          (fun _ _ _ _ h => h.not_swap) hYd hYsi hYsj hYm hpq
          ((hO n Y i j p.1 p.2 hp.2.2 dP).1 op) ((hO n Y i j q.1 q.2 hq.2.2 dQ).1 oq) hcd
      · rw [overPoints_eq_pointsOf_swap]
        exact ncard_pointsOf_inter_of_pair (R := fun a s b t => Y.PassesOver b t a s)
          (fun a s b t m m' => Y.passesOver_add_int_mul b a t s m' m)
          (fun _ _ _ _ h => h.not_swap) hYd hYsi hYsj hYm hpq
          ((hO n Y i j p.1 p.2 hp.2.2 dP).1 op) ((hO n Y i j q.1 q.2 hq.2.2 dQ).1 oq) hcd.symm
    refine ncard_mod_two_eq_of_diff_eq hdiff.symm hYin.1 (hXin ▸ Set.finite_empty) ?_
    rw [hYin.2, hXin, Set.ncard_empty]
  rcases h with ⟨e, i, j, a, b, a', b', p, q, h⟩ | ⟨e, i, j, a, b, a', b', p, q, h⟩
  · exact key h
  · exact (key h).symm

/-- A third move keeps the parity of the number of vertices at which a component passes over
another: inside the disc, the three vertices of the triangle are replaced by three vertices of
the same arcs, read in the same way. -/
theorem IsMove3.ncard_overPoints_mod_two
    {X Y : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n}
    (h : X.IsMove3 Y)
    {c d : Fin n} (hcd : c ≠ d) :
    (Y.overPoints c d).ncard % 2 = (X.overPoints c d).ncard % 2 := by
  obtain ⟨e, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', he, hout, hX, hY, -, -, -⟩ := h
  obtain ⟨hXd, hXsi, hXsj, hXsk, hXx, hXy, hXz, oXx, oXy, oXz⟩ := hX
  obtain ⟨hYd, hYsi, hYsj, hYsk, hYx, hYy, hYz, oYx, oYy, oYz⟩ := hY
  have hdiff := overPoints_diff_eq he.isClosed_disc
    (p := fun m u => PlaneDiagram.InArc i a b m u ∨ PlaneDiagram.InArc j a' b' m u ∨
      PlaneDiagram.InArc k a'' b'' m u)
    (fun m u hp => hout m u (fun h1 => hp (Or.inl h1)) (fun h2 => hp (Or.inr (Or.inl h2)))
      fun h3 => hp (Or.inr (Or.inr h3)))
    (fun m u hp => (hXd m u).2 (hp.imp PlaneDiagram.InArc.onArc
      (Or.imp PlaneDiagram.InArc.onArc PlaneDiagram.InArc.onArc)))
    (fun m u hp => (hYd m u).2 (hp.imp PlaneDiagram.InArc.onArc
      (Or.imp PlaneDiagram.InArc.onArc PlaneDiagram.InArc.onArc))) c d
  have mXx : x ∈ X.arcMeet i a b j a' b' := hXx ▸ Set.mem_singleton x
  have mXy : y ∈ X.arcMeet i a b k a'' b'' := hXy ▸ Set.mem_singleton y
  have mXz : z ∈ X.arcMeet j a' b' k a'' b'' := hXz ▸ Set.mem_singleton z
  have mYx : x' ∈ Y.arcMeet i a b j a' b' := hYx ▸ Set.mem_singleton x'
  have mYy : y' ∈ Y.arcMeet i a b k a'' b'' := hYy ▸ Set.mem_singleton y'
  have mYz : z' ∈ Y.arcMeet j a' b' k a'' b'' := hYz ▸ Set.mem_singleton z'
  have dXx : X i x.1 ∈ disc e := (hXd i x.1).2 (Or.inl ⟨rfl, 0, by simpa using mXx.1⟩)
  have dXy : X i y.1 ∈ disc e := (hXd i y.1).2 (Or.inl ⟨rfl, 0, by simpa using mXy.1⟩)
  have dXz : X j z.1 ∈ disc e := (hXd j z.1).2 (Or.inr (Or.inl ⟨rfl, 0, by simpa using mXz.1⟩))
  have dYx : Y i x'.1 ∈ disc e := (hYd i x'.1).2 (Or.inl ⟨rfl, 0, by simpa using mYx.1⟩)
  have dYy : Y i y'.1 ∈ disc e := (hYd i y'.1).2 (Or.inl ⟨rfl, 0, by simpa using mYy.1⟩)
  have dYz : Y j z'.1 ∈ disc e :=
    (hYd j z'.1).2 (Or.inr (Or.inl ⟨rfl, 0, by simpa using mYz.1⟩))
  have nXx : ¬ SameParam i j x.1 x.2 := not_sameParam_of_planeDet_pos oXx
  have nXy : ¬ SameParam i k y.1 y.2 := not_sameParam_of_planeDet_pos oXy
  have nXz : ¬ SameParam j k z.1 z.2 := not_sameParam_of_planeDet_pos oXz
  have nYx : ¬ SameParam i j x'.1 x'.2 := not_sameParam_of_planeDet_pos oYx
  have nYy : ¬ SameParam i k y'.1 y'.2 := not_sameParam_of_planeDet_pos oYy
  have nYz : ¬ SameParam j k z'.1 z'.2 := not_sameParam_of_planeDet_pos oYz
  have hin : (Y.overPoints c d ∩ disc e).Finite ∧ (X.overPoints c d ∩ disc e).Finite ∧
      (Y.overPoints c d ∩ disc e).ncard = (X.overPoints c d ∩ disc e).ncard := by
    rcases he.overIn_iff_passesOver with hO | hO
    · obtain ⟨ptX, hiX, hSX⟩ := exists_pointsOf_inter_eq_image (R := X.PassesOver)
        (fun a s b t m m' => X.passesOver_add_int_mul a b s t m m')
        (fun _ _ _ _ h => h.not_swap) hXd hXsi hXsj hXsk hXx hXy hXz nXx nXy nXz
        ((hO n X i j x.1 x.2 mXx.2.2 dXx).1 oXx) ((hO n X i k y.1 y.2 mXy.2.2 dXy).1 oXy)
        ((hO n X j k z.1 z.2 mXz.2.2 dXz).1 oXz) hcd
      obtain ⟨ptY, hiY, hSY⟩ := exists_pointsOf_inter_eq_image (R := Y.PassesOver)
        (fun a s b t m m' => Y.passesOver_add_int_mul a b s t m m')
        (fun _ _ _ _ h => h.not_swap) hYd hYsi hYsj hYsk hYx hYy hYz nYx nYy nYz
        ((hO n Y i j x'.1 x'.2 mYx.2.2 dYx).1 oYx) ((hO n Y i k y'.1 y'.2 mYy.2.2 dYy).1 oYy)
        ((hO n Y j k z'.1 z'.2 mYz.2.2 dYz).1 oYz) hcd
      have eX : X.overPoints c d ∩ disc e = ptX '' _ := hSX
      have eY : Y.overPoints c d ∩ disc e = ptY '' _ := hSY
      rw [eX, eY, Set.ncard_image_of_injective _ hiX, Set.ncard_image_of_injective _ hiY]
      exact ⟨(Set.toFinite _).image _, (Set.toFinite _).image _, rfl⟩
    · obtain ⟨ptX, hiX, hSX⟩ := exists_pointsOf_inter_eq_image
        (R := fun a s b t => X.PassesOver b t a s)
        (fun a s b t m m' => X.passesOver_add_int_mul b a t s m' m)
        (fun _ _ _ _ h => h.not_swap) hXd hXsi hXsj hXsk hXx hXy hXz nXx nXy nXz
        ((hO n X i j x.1 x.2 mXx.2.2 dXx).1 oXx) ((hO n X i k y.1 y.2 mXy.2.2 dXy).1 oXy)
        ((hO n X j k z.1 z.2 mXz.2.2 dXz).1 oXz) hcd.symm
      obtain ⟨ptY, hiY, hSY⟩ := exists_pointsOf_inter_eq_image
        (R := fun a s b t => Y.PassesOver b t a s)
        (fun a s b t m m' => Y.passesOver_add_int_mul b a t s m' m)
        (fun _ _ _ _ h => h.not_swap) hYd hYsi hYsj hYsk hYx hYy hYz nYx nYy nYz
        ((hO n Y i j x'.1 x'.2 mYx.2.2 dYx).1 oYx) ((hO n Y i k y'.1 y'.2 mYy.2.2 dYy).1 oYy)
        ((hO n Y j k z'.1 z'.2 mYz.2.2 dYz).1 oYz) hcd.symm
      rw [overPoints_eq_pointsOf_swap X, overPoints_eq_pointsOf_swap Y, hSX, hSY,
        Set.ncard_image_of_injective _ hiX, Set.ncard_image_of_injective _ hiY]
      exact ⟨(Set.toFinite _).image _, (Set.toFinite _).image _, rfl⟩
  exact ncard_mod_two_eq_of_diff_eq hdiff.symm hin.1 hin.2.1 (by rw [hin.2.2])

/-! ### The generated relation -/

/-- **Isotopies and moves keep the parity of the number of overcrossings.**  If a sequence of
isotopies of the plane and moves transforms the marked diagram `D` into `D'` and induces the
correspondence `e` of components, then for two different components `i` and `j` of `D` the
number of vertices at which the `i`-th passes over the `j`-th has the same parity as the number
of vertices of `D'` at which the `e i`-th component passes over the `e j`-th. -/
theorem MoveEquivalentVia.ncard_overPoints_mod_two
    {D : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n}
    {D' : MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n'}
    {e : Fin n ≃ Fin n'} (h : D.MoveEquivalentVia e D')
    {i j : Fin n} (hij : i ≠ j) :
    (D'.overPoints (e i) (e j)).ncard % 2 = (D.overPoints i j).ncard % 2 := by
  induction h with
  | refl => rfl
  | isotopy _ hiso ih =>
    obtain ⟨g, hg, hS⟩ := hiso.exists_overPoints_eq_image ((Equiv.injective _).ne hij)
    rw [Equiv.trans_apply, Equiv.trans_apply, hS, Set.ncard_image_of_injective _ hg]
    exact ih
  | move1 _ hm ih =>
    rw [hm.overPoints_eq ((Equiv.injective _).ne hij)]
    exact ih
  | move2 _ hm ih =>
    rw [hm.ncard_overPoints_mod_two ((Equiv.injective _).ne hij)]
    exact ih
  | move3 _ hm ih =>
    rw [hm.ncard_overPoints_mod_two ((Equiv.injective _).ne hij)]
    exact ih

/-- **The clasp is not two disjoint circles.**  The marked diagram of the clasp of the circle
and the finger, in which the finger passes over the circle at one crossing and under it at the
other, is not transformed by isotopies of the plane and moves into the marked diagram of the two
disjoint circles, whatever the correspondence of components: in the clasp the finger passes over
the circle at exactly one vertex, and in the other diagram no component passes over another. -/
theorem not_moveEquivalentVia_clasp (o₁ o₂ : Bool) (e : Fin 2 ≃ Fin 2) :
    ¬ (ofPlane (Witness.bigonDiagram true true false)).MoveEquivalentVia e
      (ofPlane (Witness.bigonDiagram false o₁ o₂)) := by
  intro h
  have hpi := Real.pi_pos
  have h1 := h.ncard_overPoints_mod_two (i := 1) (j := 0) (by decide)
  have hempty : (ofPlane (Witness.bigonDiagram false o₁ o₂)).overPoints (e 1) (e 0) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 ?_
    rintro x ⟨s, t, hs, ht, -⟩
    have hne : ¬ SameParam (e 1) (e 0) s t := fun hs' =>
      absurd (e.injective hs'.1) (by decide)
    have hmem := (Witness.bigonDiagram false o₁ o₂).mem_crossings (hs.trans ht.symm) hne
    rw [Witness.crossings_bigonDiagram_false] at hmem
    exact hmem
  have hU : (Witness.bigonDiagram true true false).IsOver 1 (2 * Real.pi / 3) :=
    (Witness.bigonDiagram_isOver_one_upper true false).2 rfl
  have hupper : Witness.bigonDiagram true true false 1 (2 * Real.pi / 3) =
      Witness.bigonDiagram true true false 0 (Real.pi / 3) :=
    ((Witness.bigonDiagram_zero_eq_one_iff_of_mem true true false
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).2 ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩).symm
  have h10 : ∀ s t : ℝ, ¬ SameParam (1 : Fin 2) 0 s t := fun s t hs' => absurd hs'.1 (by decide)
  have hone : (ofPlane (Witness.bigonDiagram true true false)).overPoints 1 0 =
      {Witness.bigonDiagram true true false 1 (2 * Real.pi / 3)} := by
    ext x
    constructor
    · rintro ⟨s, t, hs, ht, hp⟩
      have ho : (Witness.bigonDiagram true true false).IsOver 1 s :=
        (planeDet_aheadSign_ofPlane_pos_iff (hs.trans ht.symm) (h10 s t)).1 hp
      exact hs.symm.trans (clasp_apply_eq_of_isOver ho hU)
    · rintro rfl
      exact ⟨2 * Real.pi / 3, Real.pi / 3, rfl, hupper.symm,
        (planeDet_aheadSign_ofPlane_pos_iff hupper (h10 _ _)).2 hU⟩
  rw [hempty, hone, Set.ncard_empty, Set.ncard_singleton] at h1
  exact absurd h1 (by decide)

end MarkedDiagram

end Diagram
