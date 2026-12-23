/-
The first page of a filtered cube of factorisations with cyclic vertex homology.
-/
import Canon.Lemmas.Dowlin.Edge
import Canon.Lemmas.Dowlin.PairFactorisation

/-!
# The first page of a cube with the circle algebras at its vertices

A `Dowlin.CircleCube` consists of graded modules over `ℚ[U_i]` at the states of a diagram, with
differentials, maps along the edges that anticommute with them and squares that anticommute up
to boundaries.  The homology at a state is cyclic and is the algebra of the circles of the state,
the generator having degree the number of circles less the height up to a constant, and the
edges whose later crossings take prescribed values are not zero on homology.

Modulo the variable of a marked arc the homology of the vertices is then the reduced Khovanov
complex, in such a way that the edge maps become the reduced differential and the grading becomes
`q - 2 h` up to the constant.

## Main declarations

* `Dowlin.CircleCube`: the data.
* `Dowlin.CircleCube.exists_smul_sub_mem`, `Dowlin.CircleCube.smul_gen_mem_iff`: the homology of
  a vertex modulo the marked variable.
* `Dowlin.CircleCube.exists_chainMap`: the identification with the reduced Khovanov complex.
-/

open MvPolynomial Function KhovanovB Diagram

namespace Dowlin

/-- The height of a state: the number of its crossings with the 1-smoothing. -/
def stateHeight {D : PD} (s : D.State) : ℤ :=
  (Finset.univ.filter fun c => s c = true).card

/-- Raising one coordinate raises the height by one. -/
theorem stateHeight_update {D : PD} {s : D.State} {c : D.Crossing} (hc : s c = false) :
    stateHeight (update s c true) = stateHeight s + 1 := by
  have h : (Finset.univ.filter fun i => update s c true i = true) =
      insert c (Finset.univ.filter fun i => s i = true) := by
    ext i
    rcases eq_or_ne i c with rfl | hi
    · simp
    · simp [hi]
  rw [stateHeight, stateHeight, h, Finset.card_insert_of_notMem (by simp [hc]), Nat.cast_add,
    Nat.cast_one]

/-- A cube of graded modules over `ℚ[U_i]` whose vertices have the algebras of the circles as
homology. -/
structure CircleCube (D : PD) (ι : Type*) (V : D.State → Type*) [∀ s, AddCommGroup (V s)]
    [∀ s, Module (MvPolynomial ι ℚ) (V s)] [∀ s, Module ℚ (V s)] where
  /-- The variables as multiples of the arcs. -/
  toArcs : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial D.Edge ℚ
  toArcs_surjective : Surjective toArcs
  toArcs_isHomogeneous : ∀ (k : ℕ) (r : MvPolynomial ι ℚ),
    r.IsHomogeneous k → (toArcs r).IsHomogeneous k
  /-- The marked arc. -/
  pt : D.Edge
  /-- The element set to zero. -/
  marked : MvPolynomial ι ℚ
  marked_isHomogeneous : marked.IsHomogeneous 1
  marked_eq : ∃ e : ℚ, e ≠ 0 ∧ toArcs marked = MvPolynomial.C e * X pt
  marked_regular : ∀ (s : D.State) (v : V s), marked • v = 0 → v = 0
  /-- The component of one degree. -/
  component : ∀ s, ℤ → V s →ₗ[ℚ] V s
  component_smul : ∀ (s : D.State) (g : ℤ) (k : ℕ) (r : MvPolynomial ι ℚ) (v : V s),
    r.IsHomogeneous k → component s g (r • v) = r • component s (g + 2 * k) v
  /-- The differential of a vertex. -/
  diff : ∀ s, V s →ₗ[MvPolynomial ι ℚ] V s
  diff_diff : ∀ s v, diff s (diff s v) = 0
  component_diff : ∀ s g v, component s g (diff s v) = diff s (component s (g + 2) v)
  /-- The map of an edge. -/
  edge : ∀ s t, V s →ₗ[MvPolynomial ι ℚ] V t
  component_edge : ∀ (s : D.State) (c : D.Crossing), s c = false → ∀ g v,
    component (update s c true) g (edge s (update s c true) v) =
      edge s (update s c true) (component s (g + 2) v)
  diff_edge : ∀ (s : D.State) (c : D.Crossing), s c = false → ∀ v,
    diff (update s c true) (edge s (update s c true) v) + edge s (update s c true) (diff s v) = 0
  edge_edge : ∀ (s : D.State) (c c' : D.Crossing), c ≠ c' → s c = false → s c' = false →
    ∀ v, diff s v = 0 →
      edge (update s c true) (update (update s c true) c' true) (edge s (update s c true) v) +
        edge (update s c' true) (update (update s c true) c' true) (edge s (update s c' true) v) ∈
      LinearMap.range (diff (update (update s c true) c' true))
  /-- The generator of the homology of a vertex. -/
  gen : ∀ s, V s
  isCyclic : ∀ s, LinearMap.IsCyclicHomology (diff s) ⊥
    ((squareIdeal ℚ (D.Circle s)).comap ((rename (D.circleOf s)).comp toArcs)) (gen s)
  /-- The shift of the degree. -/
  shift : ℤ
  component_gen : ∀ s g, component s g (gen s) =
    if g = (Fintype.card (D.Circle s) : ℤ) - stateHeight s + shift then gen s else 0
  /-- The prescribed values of the later crossings. -/
  base : D.State
  edge_gen_notMem : ∀ (s : D.State) (c : D.Crossing), s c = false →
    (∀ j, c < j → s j = base j) →
      edge s (update s c true) (gen s) ∉ LinearMap.range (diff (update s c true))

namespace CircleCube

variable {D : PD} {ι : Type*} {V : D.State → Type*} [∀ s, AddCommGroup (V s)]
  [∀ s, Module (MvPolynomial ι ℚ) (V s)] [∀ s, Module ℚ (V s)] (Q : CircleCube D ι V)

/-- The multiples of the marked variable. -/
noncomputable def markedRange (s : D.State) : Submodule (MvPolynomial ι ℚ) (V s) :=
  LinearMap.range (Q.marked • LinearMap.id)

/-- The elements of `markedRange`. -/
theorem mem_markedRange {s : D.State} {v : V s} :
    v ∈ Q.markedRange s ↔ ∃ w, Q.marked • w = v :=
  Iff.rfl

/-- The components of a multiple of the marked variable are such multiples. -/
theorem component_mem_markedRange (s : D.State) (g : ℤ) {v : V s} (hv : v ∈ Q.markedRange s) :
    Q.component s g v ∈ Q.markedRange s := by
  obtain ⟨w, rfl⟩ := hv
  exact ⟨_, (Q.component_smul s g 1 Q.marked w Q.marked_isHomogeneous).symm⟩

/-- The homogeneous components commute with the map to the arcs. -/
theorem toArcs_homogeneousComponent (r : MvPolynomial ι ℚ) (k : ℕ) :
    Q.toArcs (homogeneousComponent k r) = homogeneousComponent k (Q.toArcs r) := by
  conv_rhs => rw [← sum_homogeneousComponent r]
  rw [map_sum, map_sum]
  have h : ∀ i, homogeneousComponent k (Q.toArcs (homogeneousComponent i r)) =
      if k = i then Q.toArcs (homogeneousComponent i r) else 0 := fun i =>
    homogeneousComponent_of_mem (Q.toArcs_isHomogeneous _ _ (homogeneousComponent_isHomogeneous i r))
  simp only [h, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · rw [homogeneousComponent_eq_zero k r (by omega), map_zero]

/-- A multiple of a generator is a boundary exactly when it vanishes in the algebra of circles. -/
theorem smul_gen_mem_range_iff (s : D.State) (r : MvPolynomial ι ℚ) :
    r • Q.gen s ∈ LinearMap.range (Q.diff s) ↔
      rename (D.circleOf s) (Q.toArcs r) ∈ squareIdeal ℚ (D.Circle s) := by
  have h := (Q.isCyclic s).smul_mem_iff r
  rwa [sup_bot_eq] at h

/-- The generator is a cycle. -/
theorem diff_gen (s : D.State) : Q.diff s (Q.gen s) = 0 := by
  simpa using (Q.isCyclic s).map_mem

/-- A cycle is a multiple of the generator up to a boundary. -/
theorem exists_eq_smul_add {s : D.State} {v : V s} (hv : Q.diff s v = 0) :
    ∃ (r : MvPolynomial ι ℚ) (b : V s), v = r • Q.gen s + Q.diff s b := by
  obtain ⟨r, hr⟩ := (Q.isCyclic s).exists_smul v (by simp [hv])
  rw [sup_bot_eq] at hr
  obtain ⟨b, hb⟩ := hr
  exact ⟨r, b, by rw [hb, add_sub_cancel]⟩

/-- **The cycles modulo the marked variable** are multiples of the generator up to boundaries and
multiples of the marked variable. -/
theorem exists_smul_sub_mem {s : D.State} {v : V s}
    (hv : Q.diff s v ∈ Q.markedRange s) :
    ∃ r : MvPolynomial ι ℚ, v - r • Q.gen s ∈
      LinearMap.range (Q.diff s) ⊔ Q.markedRange s := by
  obtain ⟨w, hw⟩ := hv
  simp only [LinearMap.smul_apply, LinearMap.id_apply] at hw
  have hw0 : Q.diff s w = 0 := Q.marked_regular s _ (by
    rw [← map_smul, hw, Q.diff_diff])
  obtain ⟨r, b, hr⟩ := Q.exists_eq_smul_add hw0
  have hr0 : rename (D.circleOf s) (Q.toArcs r) ∈ squareIdeal ℚ (D.Circle s) := by
    obtain ⟨e, he, hU⟩ := Q.marked_eq
    classical
    refine mem_squareIdeal_of_X_mul_mem (a := D.circleOf s Q.pt) ?_
    have h : (Q.marked * r) • Q.gen s ∈ LinearMap.range (Q.diff s) := by
      refine ⟨v - Q.marked • b, ?_⟩
      rw [mul_smul, map_sub, map_smul, ← hw, hr, smul_add, add_sub_cancel_right]
    rw [smul_gen_mem_range_iff, map_mul, map_mul, hU, map_mul, rename_C, rename_X,
      mul_assoc] at h
    have h' := Ideal.mul_mem_left _ (MvPolynomial.C e⁻¹) h
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ he, map_one, one_mul] at h'
  obtain ⟨b', hb'⟩ := (Q.smul_gen_mem_range_iff s r).2 hr0
  obtain ⟨r', b'', h⟩ := Q.exists_eq_smul_add (v := v - Q.marked • (b' + b)) (by
    rw [map_sub, map_smul, map_add, hb', ← hr, hw, sub_self])
  refine ⟨r', Submodule.mem_sup.2 ⟨_, ⟨b'', rfl⟩, _, ⟨b' + b, rfl⟩, ?_⟩⟩
  rw [LinearMap.smul_apply, LinearMap.id_apply]
  rw [sub_eq_iff_eq_add] at h
  conv_rhs => rw [h]
  abel

/-- **The homology of a vertex modulo the marked variable** is the algebra of the circles with
the marked circle killed. -/
theorem smul_gen_mem_iff (s : D.State) (r : MvPolynomial ι ℚ) :
    r • Q.gen s ∈ LinearMap.range (Q.diff s) ⊔
        Q.markedRange s ↔
      rename (D.circleOf s) (Q.toArcs r) ∈
        squareIdeal ℚ (D.Circle s) ⊔ Ideal.span {X (D.circleOf s Q.pt)} := by
  obtain ⟨e, he, hU⟩ := Q.marked_eq
  constructor
  · intro h
    obtain ⟨_, ⟨b, rfl⟩, _, ⟨w, rfl⟩, h⟩ := Submodule.mem_sup.1 h
    simp only [LinearMap.smul_apply, LinearMap.id_apply] at h
    have hw0 : Q.diff s w = 0 := Q.marked_regular s _ (by
      have h' := congrArg (Q.diff s) h
      rwa [map_add, Q.diff_diff, zero_add, map_smul, map_smul, Q.diff_gen, smul_zero] at h')
    obtain ⟨r', b', hw⟩ := Q.exists_eq_smul_add hw0
    have h1 : (r - Q.marked * r') • Q.gen s ∈ LinearMap.range (Q.diff s) := by
      refine ⟨b + Q.marked • b', ?_⟩
      rw [sub_smul, mul_smul, ← h, hw, map_add, map_smul, smul_add]
      abel
    rw [smul_gen_mem_range_iff, map_sub, map_sub, map_mul, map_mul, hU, map_mul, rename_C,
      rename_X] at h1
    rw [← sub_add_cancel (rename (D.circleOf s) (Q.toArcs r))
      (MvPolynomial.C e * X (D.circleOf s Q.pt) * rename (D.circleOf s) (Q.toArcs r'))]
    exact add_mem (Ideal.mem_sup_left h1) (Ideal.mem_sup_right
      (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))))
  · intro h
    obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.1 h
    obtain ⟨w₀, rfl⟩ := Ideal.mem_span_singleton'.1 hj
    obtain ⟨w₁, rfl⟩ := rename_surjective _ (D.circleOf_surjective s) w₀
    obtain ⟨r', hr'⟩ := Q.toArcs_surjective (MvPolynomial.C e⁻¹ * w₁)
    have h1 : (r - Q.marked * r') • Q.gen s ∈ LinearMap.range (Q.diff s) := by
      rw [smul_gen_mem_range_iff, map_sub, map_mul, hU, hr', map_sub, ← hij]
      convert hi using 1
      have he' : (MvPolynomial.C e * X Q.pt * (MvPolynomial.C e⁻¹ * w₁) :
          MvPolynomial D.Edge ℚ) = w₁ * X Q.pt := by
        rw [mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ he, map_one, one_mul, mul_comm]
      rw [he', map_mul, rename_X, add_sub_cancel_right]
    refine Submodule.mem_sup.2 ⟨_, h1, _, ⟨r' • Q.gen s, rfl⟩, ?_⟩
    rw [LinearMap.smul_apply, LinearMap.id_apply, sub_smul, mul_smul, sub_add_cancel]

/-- The degree `g` component of a multiple of a generator. -/
theorem component_smul_gen (s : D.State) (g : ℤ) (r : MvPolynomial ι ℚ) (k : ℕ)
    (hk : g + 2 * k = (Fintype.card (D.Circle s) : ℤ) - stateHeight s + Q.shift) :
    Q.component s g (r • Q.gen s) = homogeneousComponent k r • Q.gen s := by
  conv_lhs => rw [← sum_homogeneousComponent r]
  rw [Finset.sum_smul, map_sum]
  simp only [Q.component_smul _ _ _ _ _ (homogeneousComponent_isHomogeneous _ r),
    Q.component_gen]
  rw [Finset.sum_eq_single k]
  · rw [if_pos hk]
  · intro i _ hi
    rw [if_neg (by omega), smul_zero]
  · intro hk'
    rw [if_pos hk, homogeneousComponent_eq_zero k r (by simpa using hk'), zero_smul]

variable [∀ s, IsScalarTower ℚ (MvPolynomial ι ℚ) (V s)]

omit [∀ s, IsScalarTower ℚ (MvPolynomial ι ℚ) (V s)] in
/-- The edge maps carry the generators to homogeneous multiples of the generators up to
boundaries. -/
theorem exists_rep (s : D.State) (c : D.Crossing) (hc : s c = false) :
    ∃ r : MvPolynomial ι ℚ,
      r.IsHomogeneous (if D.circleOf s (D.edgeOf (c, 0)) = D.circleOf s (D.edgeOf (c, 2))
        then 1 else 0) ∧
      Q.edge s (update s c true) (Q.gen s) - r • Q.gen (update s c true) ∈
        LinearMap.range (Q.diff (update s c true)) := by
  set t := update s c true
  have hcyc : Q.diff t (Q.edge s t (Q.gen s)) = 0 := by
    simpa [Q.diff_gen] using Q.diff_edge s c hc (Q.gen s)
  obtain ⟨r, b, hr⟩ := Q.exists_eq_smul_add hcyc
  set k := if D.circleOf s (D.edgeOf (c, 0)) = D.circleOf s (D.edgeOf (c, 2)) then 1 else 0
    with hk
  refine ⟨homogeneousComponent k r, homogeneousComponent_isHomogeneous _ _, ?_⟩
  -- compare the components in the degree of the image of the generator
  set g := (Fintype.card (D.Circle s) : ℤ) - stateHeight s + Q.shift - 2 with hg
  have hkg : g + 2 * k = (Fintype.card (D.Circle t) : ℤ) - stateHeight t + Q.shift := by
    simp only [t]
    have h2 := stateHeight_update hc
    rcases PlanarCube.card_circle_update D.isPlanar s c hc with ⟨he, hcard⟩ | ⟨he, hcard⟩
    · rw [hg, hk, if_neg he]
      omega
    · rw [hg, hk, if_pos he]
      omega
  have h := congrArg (Q.component t g) hr
  rw [Q.component_edge s c hc, Q.component_gen, if_pos (by omega), map_add,
    Q.component_smul_gen t g r k hkg, Q.component_diff] at h
  exact ⟨Q.component t (g + 2) b, by rw [h, add_sub_cancel_left]⟩

omit [∀ s, IsScalarTower ℚ (MvPolynomial ι ℚ) (V s)] in
/-- An edge map sends boundaries to boundaries. -/
theorem edge_mem_range {s : D.State} {c : D.Crossing} (hc : s c = false) {v : V s}
    (hv : v ∈ LinearMap.range (Q.diff s)) :
    Q.edge s (update s c true) v ∈ LinearMap.range (Q.diff (update s c true)) := by
  obtain ⟨b, rfl⟩ := hv
  exact ⟨-Q.edge s (update s c true) b, by
    rw [map_neg, neg_eq_iff_add_eq_zero, Q.diff_edge s c hc b]⟩

omit [∀ s, IsScalarTower ℚ (MvPolynomial ι ℚ) (V s)] in
/-- An edge map keeps the multiples of the marked variable up to boundaries. -/
theorem edge_mem_sup {s : D.State} {c : D.Crossing} (hc : s c = false) {v : V s}
    (hv : v ∈ LinearMap.range (Q.diff s) ⊔
      Q.markedRange s) :
    Q.edge s (update s c true) v ∈ LinearMap.range (Q.diff (update s c true)) ⊔
      Q.markedRange (update s c true) := by
  obtain ⟨x, hx, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
  rw [map_add]
  exact add_mem (Submodule.mem_sup_left (Q.edge_mem_range hc hx))
    (Submodule.mem_sup_right ⟨Q.edge s (update s c true) w, by simp⟩)

/-- **The first page is the reduced Khovanov complex.**  There are linear maps from the cycles of
the vertices modulo the marked variable onto the reduced chains at these states, whose kernels
are the boundaries and the multiples of the marked variable, which take degree `g` to
`q - 2 h = g - shift` and carry the edge maps to the reduced differential. -/
theorem exists_chainMap :
    ∃ Ψ : ∀ s : D.State, ((Q.markedRange s).comap (Q.diff s)).restrictScalars ℚ →ₗ[ℚ]
        (ReducedState D Q.pt → ℚ),
      (∀ s v x, Ψ s v x ≠ 0 → x.1.state = s) ∧
      (∀ s g v x, Q.component s g v.1 = v.1 → Ψ s v x ≠ 0 →
        x.1.qDegree - 2 * x.1.height = g - Q.shift) ∧
      (∀ s g f, (∀ x, f x ≠ 0 → x.1.state = s ∧ x.1.qDegree - 2 * x.1.height = g - Q.shift) →
        ∃ v, Q.component s g v.1 = v.1 ∧ Ψ s v = f) ∧
      (∀ s v, Ψ s v = 0 ↔ v.1 ∈ LinearMap.range (Q.diff s) ⊔
        Q.markedRange s) ∧
      ∀ s v (w : ∀ c : D.Crossing, ((Q.markedRange (update s c true)).comap
            (Q.diff (update s c true))).restrictScalars ℚ),
        (∀ c, s c = false → (w c).1 = Q.edge s (update s c true) v.1) →
          reducedDifferential ℚ D Q.pt (Ψ s v) =
            ∑ c, if s c = false then Ψ (update s c true) (w c) else 0 := by
  classical
  have hrep : ∀ s c, ∃ r : MvPolynomial ι ℚ, s c = false → r.IsHomogeneous
      (if D.circleOf s (D.edgeOf (c, 0)) = D.circleOf s (D.edgeOf (c, 2)) then 1 else 0) ∧
      Q.edge s (update s c true) (Q.gen s) - r • Q.gen (update s c true) ∈
        LinearMap.range (Q.diff (update s c true)) := fun s c =>
    if hc : s c = false then (Q.exists_rep s c hc).imp fun _ h _ => h
    else ⟨0, fun h => absurd h hc⟩
  choose rep hrep using hrep
  -- a polynomial at the source gives its product with the representative at the target
  have hmul : ∀ s c, s c = false → ∀ a,
      a • Q.gen s ∈ LinearMap.range (Q.diff s) →
        (a * rep s c) • Q.gen (update s c true) ∈ LinearMap.range (Q.diff (update s c true)) := by
    intro s c hc a ha
    have h := sub_mem (Q.edge_mem_range hc ha) (Submodule.smul_mem _ a (hrep s c hc).2)
    rwa [map_smul, ← smul_sub, sub_sub_cancel, ← mul_smul] at h
  obtain ⟨η, hη0, hη⟩ := exists_scale_circleChain (fun s c => Q.toArcs (rep s c))
    (fun s c hc => (Q.toArcs_isHomogeneous _ _ (hrep s c hc).1).rename_isHomogeneous)
    (fun s c hc r hr => by
      obtain ⟨a, rfl⟩ := Q.toArcs_surjective r
      rw [← map_mul Q.toArcs, ← Q.smul_gen_mem_range_iff]
      exact hmul s c hc a ((Q.smul_gen_mem_range_iff s a).2 hr))
    (fun s c c' hne hc hc' => by
      rw [← map_mul Q.toArcs, ← map_mul Q.toArcs, ← map_add Q.toArcs, ← Q.smul_gen_mem_range_iff]
      -- both composites of the square against the products of the representatives
      have key : ∀ c c', s c = false → update s c true c' = false →
          Q.edge (update s c true) (update (update s c true) c' true)
              (Q.edge s (update s c true) (Q.gen s)) -
            (rep s c * rep (update s c true) c') • Q.gen (update (update s c true) c' true) ∈
          LinearMap.range (Q.diff (update (update s c true) c' true)) := by
        intro c c' hc hc'
        have h := add_mem (Q.edge_mem_range hc' (hrep s c hc).2)
          (Submodule.smul_mem _ (rep s c) (hrep _ _ hc').2)
        rwa [map_sub, map_smul, smul_sub, sub_add_sub_cancel, ← mul_smul] at h
      have h1 := key c c' hc (by rw [update_of_ne hne.symm]; exact hc')
      have h2 := key c' c hc' (by rw [update_of_ne hne]; exact hc)
      rw [update_comm hne.symm] at h2
      have h := sub_mem (Q.edge_edge s c c' hne hc hc' _ (Q.diff_gen s)) (add_mem h1 h2)
      rw [add_smul]
      convert h using 1
      abel)
    Q.base
    (fun s c hc hlater h0 => by
      rw [← Q.smul_gen_mem_range_iff] at h0
      refine Q.edge_gen_notMem s c hc hlater ?_
      simpa using add_mem (hrep s c hc).2 h0)
    Q.pt
  -- the chain of a polynomial at one state
  let G : ∀ s : D.State, MvPolynomial ι ℚ →ₗ[ℚ] (ReducedState D Q.pt → ℚ) := fun s =>
    circleChain Q.pt η ∘ₗ LinearMap.single ℚ (fun _ : D.State => MvPolynomial D.Edge ℚ) s ∘ₗ
      Q.toArcs.toLinearMap
  have hG : ∀ s r, G s r = circleChain Q.pt η (Pi.single s (Q.toArcs r)) := fun s r => rfl
  have hG0 : ∀ s r, G s r = 0 ↔ r • Q.gen s ∈ LinearMap.range (Q.diff s) ⊔
      Q.markedRange s := by
    intro s r
    rw [hG, circleChain_eq_zero_iff _ hη0, Q.smul_gen_mem_iff]
    refine ⟨fun h => by simpa using h s, fun h t => ?_⟩
    rcases eq_or_ne t s with rfl | ht
    · simpa using h
    · simp [Pi.single_eq_of_ne ht]
  have hGsupp : ∀ s r x, G s r x ≠ 0 → x.1.state = s := fun s r x h => by
    by_contra hx
    refine h ?_
    show η x.1.state * coeff _ (rename _ ((Pi.single s (Q.toArcs r) :
      D.State → MvPolynomial D.Edge ℚ) x.1.state)) = 0
    rw [Pi.single_eq_of_ne hx, map_zero, coeff_zero, mul_zero]
  choose R hR using fun (s : D.State) (v : ((Q.markedRange s).comap (Q.diff s)).restrictScalars ℚ) =>
    Q.exists_smul_sub_mem v.2
  have hwd : ∀ s v r, v.1 - r • Q.gen s ∈ LinearMap.range (Q.diff s) ⊔
      Q.markedRange s →
        G s (R s v) = G s r := by
    intro s v r h
    rw [← sub_eq_zero, ← map_sub, hG0, sub_smul]
    have h' := sub_mem h (hR s v)
    rwa [sub_sub_sub_cancel_left] at h'
  let Ψ : ∀ s : D.State, ((Q.markedRange s).comap (Q.diff s)).restrictScalars ℚ →ₗ[ℚ]
        (ReducedState D Q.pt → ℚ) := fun s =>
    { toFun := fun v => G s (R s v)
      map_add' := fun v w => by
        rw [← map_add]
        refine hwd s _ _ ?_
        rw [add_smul, Submodule.coe_add, add_sub_add_comm]
        exact add_mem (hR s v) (hR s w)
      map_smul' := fun a v => by
        rw [RingHom.id_apply, ← map_smul]
        refine hwd s _ _ ?_
        rw [Submodule.coe_smul, smul_assoc, ← smul_sub, ← algebraMap_smul (MvPolynomial ι ℚ) a]
        exact Submodule.smul_mem _ _ (hR s v) }
  refine ⟨Ψ, fun s v x => hGsupp s _ x, ?_, ?_, ?_, ?_⟩
  · -- the grading
    intro s g v x hv hx
    have hxs := hGsupp s _ x hx
    obtain ⟨_, ⟨b, rfl⟩, _, ⟨u, rfl⟩, hbu⟩ := Submodule.mem_sup.1 (hR s v)
    simp only [LinearMap.smul_apply, LinearMap.id_apply] at hbu
    -- only the component of the generator's degree less the given one contributes
    set N := (Fintype.card (D.Circle s) : ℤ) - stateHeight s + Q.shift with hN
    by_cases hgk : ∃ k : ℕ, g + 2 * k = N
    · obtain ⟨k, hk⟩ := hgk
      have h : Ψ s v = G s (homogeneousComponent k (R s v)) := by
        refine hwd s v _ ?_
        have h1 : v.1 = R s v • Q.gen s + (Q.diff s b + Q.marked • u) := by
          rw [hbu, add_sub_cancel]
        nth_rw 1 [← hv]
        rw [h1, map_add, Q.component_smul_gen s g _ k hk, add_sub_cancel_left, map_add]
        refine add_mem (Submodule.mem_sup_left ⟨_, (Q.component_diff ..).symm⟩)
          (Submodule.mem_sup_right ?_)
        exact Q.component_mem_markedRange s g ⟨u, rfl⟩
      rw [h] at hx
      have hδ := delta_of_circleChain_ne_zero Q.pt η
        (Pi.single s (Q.toArcs (homogeneousComponent k (R s v)))) x (k := k) (by
          rw [hxs, Pi.single_eq_same]
          exact (Q.toArcs_isHomogeneous _ _
            (homogeneousComponent_isHomogeneous k (R s v))).rename_isHomogeneous) hx
      rw [hxs] at hδ
      have hh : x.1.height = stateHeight x.1.state := rfl
      rw [hxs] at hh
      omega
    · exfalso
      have h : Ψ s v = G s 0 := by
        refine hwd s v 0 ?_
        rw [zero_smul, sub_zero, ← hv]
        have h1 : v.1 = R s v • Q.gen s + (Q.diff s b + Q.marked • u) := by
          rw [hbu, add_sub_cancel]
        have h0 : Q.component s g (R s v • Q.gen s) = 0 := by
          conv_lhs => rw [← sum_homogeneousComponent (R s v)]
          rw [Finset.sum_smul, map_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [Q.component_smul _ _ _ _ _ (homogeneousComponent_isHomogeneous i _),
            Q.component_gen, if_neg fun hi => hgk ⟨i, hi⟩, smul_zero]
        rw [h1, map_add, h0, zero_add, map_add]
        exact add_mem (Submodule.mem_sup_left ⟨_, (Q.component_diff ..).symm⟩)
          (Submodule.mem_sup_right (Q.component_mem_markedRange s g ⟨u, rfl⟩))
      rw [h, map_zero] at hx
      exact hx rfl
  · -- surjectivity
    intro s g f hf
    by_cases hf0 : f = 0
    · exact ⟨0, by simp, by rw [hf0, map_zero]⟩
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hf0
    obtain ⟨hxs₀, hδ₀⟩ := hf x₀ hx₀
    obtain ⟨r, hr⟩ := circleChain_surjective Q.pt hη0 f
    obtain ⟨a, ha⟩ := Q.toArcs_surjective (r s)
    set k := (Finset.univ.filter fun C => x₀.1.label C = true).card with hk
    have hkdeg : ∀ x : ReducedState D Q.pt, f x ≠ 0 →
        ∑ C, (x.1.label C).toNat = k ∧
          g + 2 * k = (Fintype.card (D.Circle s) : ℤ) - stateHeight s + Q.shift := by
      have hcard : ∀ x : ReducedState D Q.pt, f x ≠ 0 →
          g + 2 * (∑ C, (x.1.label C).toNat : ℕ) =
            (Fintype.card (D.Circle s) : ℤ) - stateHeight s + Q.shift := by
        intro x hx
        obtain ⟨rfl, hδ⟩ := hf x hx
        have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset _))
          (fun C => x.1.label C = true)
        have htrue : ∑ C, (x.1.label C).toNat =
            (Finset.univ.filter fun C => x.1.label C = true).card := by
          rw [Finset.card_filter]
          exact Finset.sum_congr rfl fun C _ => by cases x.1.label C <;> rfl
        simp only [Bool.not_eq_true, Finset.card_univ] at hsplit
        have hh : x.1.height = stateHeight x.1.state := rfl
        unfold EnhancedState.qDegree at hδ
        rw [htrue]
        omega
      have hk0 : ∑ C, (x₀.1.label C).toNat = k := by
        rw [hk, Finset.card_filter]
        exact Finset.sum_congr rfl fun C _ => by cases x₀.1.label C <;> rfl
      intro x hx
      have h1 := hcard x hx
      have h2 := hcard x₀ hx₀
      rw [hk0] at h2
      exact ⟨by omega, h2⟩
    have hkN := (hkdeg x₀ hx₀).2
    refine ⟨⟨homogeneousComponent k a • Q.gen s, ?_⟩, ?_, ?_⟩
    · simp [Q.diff_gen]
    · show Q.component s g (homogeneousComponent k a • Q.gen s) = _
      rw [Q.component_smul _ _ _ _ _ (homogeneousComponent_isHomogeneous k a), Q.component_gen,
        if_pos hkN]
    · refine (hwd s _ (homogeneousComponent k a) (by simp)).trans ?_
      funext x
      by_cases hxs : x.1.state = s
      swap
      · rw [of_not_not fun h => hxs (hGsupp s _ x h), of_not_not fun h => hxs (hf x h).1]
      subst hxs
      rw [← hr, hG]
      show η x.1.state * _ = η x.1.state * _
      rw [Pi.single_eq_same, ← ha, Q.toArcs_homogeneousComponent a k,
        rename_homogeneousComponent, coeff_homogeneousComponent, Finsupp.degree_eq_sum]
      simp only [labelExp_apply]
      by_cases hsum : ∑ C, (x.1.label C).toNat = k
      · simp only [hsum, if_true]
      · have hfx : f x = 0 := of_not_not fun h => hsum (hkdeg x h).1
        rw [← hr] at hfx
        change η x.1.state * _ = 0 at hfx
        rw [← ha] at hfx
        simp only [hsum, if_false, mul_zero, hfx]
  · -- the kernel
    intro s v
    show G s (R s v) = 0 ↔ _
    rw [hG0]
    refine ⟨fun h => by simpa using add_mem (hR s v) h, fun h => ?_⟩
    simpa using sub_mem h (hR s v)
  · -- the differential
    intro s v w hw
    show reducedDifferential ℚ D Q.pt (G s (R s v)) = _
    rw [hG, ← hη]
    have hsum : (fun t => ∑ c, if t c = true then
        (Pi.single s (Q.toArcs (R s v)) : D.State → MvPolynomial D.Edge ℚ) (update t c false) *
          Q.toArcs (rep (update t c false) c) else 0) =
        ∑ c, if s c = false then Pi.single (update s c true) (Q.toArcs (R s v * rep s c))
          else 0 := by
      funext t
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h : t c = true ∧ update t c false = s
      · obtain ⟨h1, rfl⟩ := h
        have hback : update (update t c false) c true = t := by
          rw [update_idem, ← h1, update_eq_self]
        rw [if_pos h1, if_pos (update_self ..), hback, Pi.single_eq_same, Pi.single_eq_same,
          map_mul]
      · have hl : (if t c = true then
            (Pi.single s (Q.toArcs (R s v)) : D.State → MvPolynomial D.Edge ℚ) (update t c false) *
              Q.toArcs (rep (update t c false) c) else 0) = 0 := by
          split_ifs with h1
          · rw [Pi.single_eq_of_ne fun h2 => h ⟨h1, h2⟩, zero_mul]
          · rfl
        rw [hl]
        split_ifs with h1
        · rw [Pi.single_eq_of_ne]
          rintro rfl
          exact h ⟨update_self .., by rw [update_idem, ← h1, update_eq_self]⟩
        · rfl
    rw [hsum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hc
    · rw [← hG]
      refine (hwd _ (w c) _ ?_).symm
      rw [hw c hc, mul_smul]
      have h := add_mem (Q.edge_mem_sup hc (hR s v))
        (Submodule.smul_mem _ (R s v) (Submodule.mem_sup_left (hrep s c hc).2))
      rwa [map_sub, map_smul, smul_sub, sub_add_sub_cancel] at h
    · rw [map_zero]

end CircleCube

end Dowlin
