/-
Lemmas only: the homology of a point cube against reduced Khovanov homology over two elements.
-/
import Canon.Lemmas.FloerApplications.KhovanovRank.EdgeGauge
import Canon.Lemmas.FloerApplications.KhovanovRank.LevelBound
import Canon.Lemmas.Dowlin.CubePage
import Canon.Lemmas.Khovanov.ReducedDiagonal
import Canon.Lemmas.Khovanov.ReducedRank

/-!
# The bound of the page of a point cube

At `t = 0` the homology of the levels of a gauged `PointCube` is that many copies of the chains of
the reduced Khovanov complex, and the induced differential is Khovanov's up to terms that raise
twice the degree less the circles and the height.  So the homology of the cube at `t = 0` is at
most that many times reduced Khovanov homology over `ZMod 2`.

## Main results

* `FarFloer.KhovanovRank.PointCube.finite_and_finrank_homologyIn_le`: the bound.
* `FarFloer.KhovanovRank.PointCube.finrank_homologyIn_le_directSum`: against all the bidegrees.
-/

open MvPolynomial Function KhovanovB Diagram Dowlin Matrix Finset SubquotientHomology
open scoped Kronecker DirectSum

namespace FarFloer.KhovanovRank

/-- The low square-free coefficients of a product with a homogeneous polynomial depend only on
the low square-free coefficients of the other factor. -/
theorem coeff_mul_labelExp_congr {C : Type} [Fintype C] {p : C}
    {f g g' : MvPolynomial C (ZMod 2)} {a n : ℕ} (hf : f.IsHomogeneous a)
    (h : ∀ ℓ : C → Bool, ℓ p = false → ∑ x, (ℓ x).toNat ≤ n →
      coeff (labelExp ℓ) g = coeff (labelExp ℓ) g')
    {ℓ : C → Bool} (hℓ : ℓ p = false) (hdeg : ∑ x, (ℓ x).toNat ≤ a + n) :
    coeff (labelExp ℓ) (f * g) = coeff (labelExp ℓ) (f * g') := by
  classical
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun x hx => ?_
  by_cases h0 : coeff x.1 f = 0
  · rw [h0, zero_mul, zero_mul]
  have hx' := mem_antidiagonal.1 hx
  have hdeg1 : ∑ i, x.1 i = a := by
    rw [← Finsupp.degree_eq_sum]
    by_contra hne
    exact h0 (hf.coeff_eq_zero hne)
  have hle : ∀ i, x.1 i + x.2 i = (ℓ i).toNat := fun i => by
    simpa using DFunLike.congr_fun hx' i
  have hx2 : x.2 = labelExp fun i => decide (x.2 i = 1) := Finsupp.ext fun i => by
    have := hle i
    have := Bool.toNat_le (ℓ i)
    rcases (show x.2 i = 0 ∨ x.2 i = 1 by omega) with h' | h' <;> simp [h']
  rw [hx2, h _ ?_ ?_]
  · have := hle p
    rw [hℓ] at this
    simp only [Bool.toNat_false] at this
    simp [show x.2 p ≠ 1 by omega]
  · have hsum : ∑ i, x.1 i + ∑ i, x.2 i = ∑ i, (ℓ i).toNat := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => hle i
    have h2 : ∑ i, (decide (x.2 i = 1)).toNat = ∑ i, x.2 i := by
      conv_rhs => rw [hx2]
      simp
    rw [h2]
    omega

/-- The element of Khovanov's edge respects the differences of squares. -/
theorem rename_mul_edgeFactor_mem {Pt A B : Type} [DecidableEq A] {f : Pt → A} {g : Pt → B}
    {p q : Pt} (hms : CubeCommutes.MergeOrSplit f g p q) (hf : Surjective f)
    (r : MvPolynomial Pt (ZMod 2)) (hr : rename f r ∈ squareIdeal (ZMod 2) A) :
    rename g (r * edgeFactor f p q) ∈ squareIdeal (ZMod 2) B := by
  -- a map between circles carries the differences of squares to differences of squares
  have hmap : ∀ {A B : Type} (φ : A → B) (w : MvPolynomial A (ZMod 2)),
      w ∈ squareIdeal (ZMod 2) A → rename φ w ∈ squareIdeal (ZMod 2) B := by
    intro A B φ w hw
    have h : squareIdeal (ZMod 2) A ≤
        (squareIdeal (ZMod 2) B).comap (rename φ).toRingHom := by
      rw [squareIdeal, Ideal.span_le]
      rintro _ ⟨⟨a, b⟩, rfl⟩
      simpa [Ideal.mem_comap] using sq_sub_sq_mem (K := ZMod 2) (φ a) (φ b)
    exact h hw
  rw [map_mul, edgeFactor]
  by_cases he : f p = f q
  · obtain ⟨R1, -, R3⟩ := hms.split he
    rw [if_pos he, map_add, rename_X, rename_X]
    obtain ⟨sec, hsec⟩ := hf.hasRightInverse
    set J : Ideal (MvPolynomial B (ZMod 2)) :=
      squareIdeal (ZMod 2) B ⊔ Ideal.span {X (g p) + X (g q)} with hJ
    -- the collapse agrees with the renaming modulo the sum of the two new circles
    have hcollapse : (Ideal.Quotient.mk J).comp (rename g).toRingHom =
        (Ideal.Quotient.mk J).comp ((rename (g ∘ sec)).toRingHom.comp (rename f).toRingHom) := by
      refine ringHom_ext (fun a => by simp) fun u => Ideal.Quotient.eq.2 ?_
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, RingHom.comp_apply, rename_X,
        Function.comp_apply]
      rcases (R3 u (sec (f u))).1 (hsec (f u)).symm with h | ⟨hu, hv⟩
      · rw [h, sub_self]
        exact zero_mem _
      · rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv]
        · rw [sub_self]; exact zero_mem _
        · rw [CharTwo.sub_eq_add]
          exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
        · rw [CharTwo.sub_eq_add, add_comm]
          exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
        · rw [sub_self]; exact zero_mem _
    have hmem : rename g r ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      refine (RingHom.congr_fun hcollapse r).trans ?_
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (hmap _ _ hr))
    obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.1 hmem
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.1 hj
    rw [← hij, add_mul, mul_assoc]
    refine add_mem (Ideal.mul_mem_right _ _ hi) (Ideal.mul_mem_left _ _ ?_)
    rw [show (X (g p) + X (g q)) * (X (g p) + X (g q)) =
      (X (g p) ^ 2 - X (g q) ^ 2 : MvPolynomial B (ZMod 2)) by
        rw [CharTwo.sub_eq_add, ← CharTwo.add_sq, sq]]
    exact sq_sub_sq_mem _ _
  · obtain ⟨-, -, R3⟩ := hms.merge he
    rw [if_neg he, map_one, mul_one]
    obtain ⟨sec, hsec⟩ := hf.hasRightInverse
    have hfac : (g ∘ sec) ∘ f = g := funext fun u =>
      (R3 (sec (f u)) u).2 (Or.inl (hsec (f u)))
    rw [← hfac, ← rename_rename]
    exact hmap _ _ hr

namespace PointCube

variable {D : PD} {R : Type} [CommRing R] [Algebra (ZMod 2) R] {σ : Type} [Fintype σ]
  {pt : D.Edge} {R₀ : Type} [CommRing R₀] [Algebra (ZMod 2) R₀] {m : ℕ}
  (Q : PointCube D pt R R₀ σ m)

/-- The height of a generator. -/
def height (x : σ) : ℕ := (univ.filter fun c => Q.vertex x c = true).card

/-- The components of a vector over one state. -/
def atState (s : D.State) : (σ → R₀) →ₗ[ZMod 2] ({x // Q.vertex x = s} → R₀) :=
  LinearMap.funLeft (ZMod 2) R₀ Subtype.val

/-- The matrix at `t = 0` never lowers a state. -/
theorem vertex_le_map (x y : σ) (h : Q.matrix.map Q.red x y ≠ 0) : Q.vertex x ≤ Q.vertex y :=
  Q.vertex_le x y fun h0 => h (by rw [Matrix.map_apply, h0, map_zero])

/-- The matrix at `t = 0` never lowers a height. -/
theorem height_le (x y : σ) (h : Q.matrix.map Q.red x y ≠ 0) : Q.height x ≤ Q.height y :=
  card_le_card fun c hc => mem_filter.2 ⟨mem_univ c, Q.vertex_le_map x y h c (mem_filter.1 hc).2⟩

/-- The matrix at `t = 0` squares to zero. -/
theorem map_mul_self : Q.matrix.map Q.red * Q.matrix.map Q.red = 0 := by
  rw [← Matrix.map_mul, Q.matrix_mul_self, Matrix.map_zero _ (map_zero _)]

/-- The image under a level, at a state. -/
theorem atState_vecMul_levelPart (r : ℕ) (v : σ → R₀) (t : D.State) :
    Q.atState t (v ᵥ* levelPart Q.height (Q.matrix.map Q.red) r) = ∑ s : D.State,
      if (∀ c, s c ≤ t c) ∧
          (univ.filter fun c => t c = true).card = (univ.filter fun c => s c = true).card + r
        then Q.atState s v ᵥ* stateBlock Q.vertex (Q.matrix.map Q.red) s t else 0 := by
  funext y
  show ∑ x, v x * levelPart Q.height (Q.matrix.map Q.red) r x y.1 = _
  rw [← Fintype.sum_fiberwise Q.vertex, Finset.sum_apply]
  refine sum_congr rfl fun s _ => ?_
  split_ifs with h
  · refine sum_congr rfl fun x _ => ?_
    rw [levelPart, Matrix.of_apply, if_pos]
    · rfl
    · rw [height, height, x.2, y.2]
      exact h.2
  · refine sum_eq_zero fun x _ => ?_
    rw [levelPart, Matrix.of_apply]
    split_ifs with hh
    · rw [height, height, x.2, y.2] at hh
      by_contra hne
      exact h ⟨x.2 ▸ y.2 ▸ Q.vertex_le_map _ _ (right_ne_zero_of_mul hne), hh⟩
    · rw [mul_zero]

/-- Comparable states of one height are equal; one height apart they are joined by an edge. -/
theorem eq_or_exists_update {s t : D.State} (h : s ≤ t) :
    ((univ.filter fun c => t c = true).card = (univ.filter fun c => s c = true).card → s = t) ∧
      ((univ.filter fun c => t c = true).card = (univ.filter fun c => s c = true).card + 1 →
        ∃ c, s c = false ∧ t = update s c true) := by
  have hsub : (univ.filter fun c => s c = true) ⊆ univ.filter fun c => t c = true := fun c hc =>
    mem_filter.2 ⟨mem_univ c, h c (mem_filter.1 hc).2⟩
  constructor
  · intro hc
    funext c
    have := congrArg (c ∈ ·) (eq_of_subset_of_card_le hsub hc.le)
    simpa using this
  · intro hc
    obtain ⟨c, hc'⟩ := card_eq_one.1 (show ((univ.filter fun c => t c = true) \
      univ.filter fun c => s c = true).card = 1 by rw [card_sdiff_of_subset hsub]; omega)
    have hmem : ∀ j, (t j = true ∧ s j ≠ true) ↔ j = c := fun j => by
      simpa using congrArg (j ∈ ·) hc'
    obtain ⟨htc, hsc⟩ := (hmem c).2 rfl
    refine ⟨c, Bool.eq_false_iff.2 hsc, funext fun j => ?_⟩
    rcases eq_or_ne j c with rfl | hj
    · rw [update_self, htc]
    · rw [update_of_ne hj]
      cases hsj : s j with
      | true => exact h j hsj
      | false => exact Bool.eq_false_iff.2 fun htj => hj ((hmem j).1 ⟨htj, by simp [hsj]⟩)

/-- The part of level zero at a state is the differential of the state. -/
theorem atState_vecMul_levelPart_zero (v : σ → R₀) (t : D.State) :
    Q.atState t (v ᵥ* levelPart Q.height (Q.matrix.map Q.red) 0) =
      Q.atState t v ᵥ* stateBlock Q.vertex (Q.matrix.map Q.red) t t := by
  rw [atState_vecMul_levelPart, Fintype.sum_eq_single t fun s hs => ?_,
    if_pos ⟨le_refl t, (Nat.add_zero _).symm⟩]
  rw [if_neg]
  exact fun h => hs ((eq_or_exists_update h.1).1 (by simpa using h.2))

/-- The part of level one at a state comes along the edges into it. -/
theorem atState_vecMul_levelPart_one (v : σ → R₀) (t : D.State) :
    Q.atState t (v ᵥ* levelPart Q.height (Q.matrix.map Q.red) 1) = ∑ c : D.Crossing,
      if t c = true then Q.atState (update t c false) v ᵥ*
        stateBlock Q.vertex (Q.matrix.map Q.red) (update t c false) t else 0 := by
  classical
  have hback : ∀ c, t c = true → update (update t c false) c true = t := fun c hc => by
    rw [update_idem, ← hc, update_eq_self]
  rw [atState_vecMul_levelPart, ← sum_filter, ← sum_filter]
  refine (sum_bij (fun c _ => update t c false) (fun c hc => ?_) (fun c hc c' hc' h => ?_)
    (fun s hs => ?_) fun _ _ => rfl).symm
  · refine mem_filter.2 ⟨mem_univ _, fun j => ?_, ?_⟩
    · rcases eq_or_ne j c with rfl | hj
      · simp
      · rw [update_of_ne hj]
    · have h := stateHeight_update (s := update t c false) (c := c) (update_self ..)
      rw [hback c (mem_filter.1 hc).2, stateHeight, stateHeight] at h
      omega
  · by_contra hne
    have h' := congrFun h c
    rw [update_self, update_of_ne hne, (mem_filter.1 hc).2] at h'
    exact Bool.false_ne_true h'
  · obtain ⟨-, hle, hcard⟩ := mem_filter.1 hs
    obtain ⟨c, hc, rfl⟩ := (eq_or_exists_update hle).2 hcard
    exact ⟨c, mem_filter.2 ⟨mem_univ c, update_self ..⟩, by rw [update_idem, ← hc, update_eq_self]⟩

/-- The combinations of the generators at `t = 0`. -/
noncomputable def combination : (D.State → Fin m → R) →ₗ[ZMod 2] (σ → R₀) where
  toFun r x := Q.redVec (Q.vertex x) (∑ i, r (Q.vertex x) i • Q.gen (Q.vertex x) i) ⟨x, rfl⟩
  map_add' r r' := funext fun x => by simp [add_smul, sum_add_distrib]
  map_smul' a r := funext fun x => by
    have h : ∑ i, (a • r) (Q.vertex x) i • Q.gen (Q.vertex x) i =
        a • ∑ i, r (Q.vertex x) i • Q.gen (Q.vertex x) i := by
      rw [smul_sum]
      exact sum_congr rfl fun i _ => smul_assoc a _ _
    rw [h, map_smul]
    rfl

/-- The combinations at a state. -/
theorem atState_combination (r : D.State → Fin m → R) (s : D.State) :
    Q.atState s (Q.combination r) = Q.redVec s (∑ i, r s i • Q.gen s i) :=
  funext fun ⟨x, hx⟩ => by subst hx; rfl

/-- The chains of the page of a family of coefficients. -/
noncomputable def pageChain :
    (D.State → Fin m → R) →ₗ[ZMod 2] (ReducedState D pt × Fin m → ZMod 2) where
  toFun r x := coeff (labelExp x.1.1.label)
    (rename (D.circleOf x.1.1.state) (Q.squareFree (r x.1.1.state x.2)))
  map_add' r r' := funext fun x => by simp
  map_smul' a r := funext fun x => by simp

/-- The value of `pageChain`. -/
theorem pageChain_apply (r : D.State → Fin m → R) (x : ReducedState D pt × Fin m) :
    Q.pageChain r x = coeff (labelExp x.1.1.label)
      (rename (D.circleOf x.1.1.state) (Q.squareFree (r x.1.1.state x.2))) :=
  rfl

/-- The kernel of `pageChain`. -/
theorem pageChain_eq_zero_iff (r : D.State → Fin m → R) :
    Q.pageChain r = 0 ↔ ∀ s i, rename (D.circleOf s) (Q.squareFree (r s i)) ∈
      squareIdeal (ZMod 2) (D.Circle s) ⊔ Ideal.span {X (D.circleOf s pt)} := by
  constructor
  · intro h s i
    exact (CharTwoKhovanov.labelChain_eq_zero_iff pt fun s => Q.squareFree (r s i)).1
      (funext fun x => congrFun h (x, i)) s
  · intro h
    funext x
    exact congrFun ((CharTwoKhovanov.labelChain_eq_zero_iff pt
      fun s => Q.squareFree (r s x.2)).2 fun s => h s x.2) x.1

/-- The images of level zero are recognised at the states. -/
theorem exists_vecMul_iff (v : σ → R₀) :
    (∃ b, v = b ᵥ* levelPart Q.height (Q.matrix.map Q.red) 0) ↔
      ∀ s, ∃ b, b ᵥ* stateBlock Q.vertex (Q.matrix.map Q.red) s s = Q.atState s v := by
  constructor
  · rintro ⟨b, rfl⟩ s
    exact ⟨Q.atState s b, (Q.atState_vecMul_levelPart_zero b s).symm⟩
  · intro h
    choose b hb using h
    refine ⟨fun x => b (Q.vertex x) ⟨x, rfl⟩, funext fun x => ?_⟩
    have he : Q.atState (Q.vertex x) (fun x => b (Q.vertex x) ⟨x, rfl⟩) = b (Q.vertex x) := by
      funext ⟨y, hy⟩
      show b (Q.vertex y) ⟨y, rfl⟩ = b (Q.vertex x) ⟨y, hy⟩
      revert hy
      generalize Q.vertex x = s
      rintro rfl
      rfl
    have h' := Q.atState_vecMul_levelPart_zero (fun x => b (Q.vertex x) ⟨x, rfl⟩) (Q.vertex x)
    rw [he, hb] at h'
    exact (congrFun h' ⟨x, rfl⟩).symm

/-- The combinations are cycles of level zero. -/
theorem combination_mem (r : D.State → Fin m → R) :
    Q.combination r ∈ levelCycles Q.height (Q.matrix.map Q.red) (ZMod 2) := by
  show Q.combination r ᵥ* levelPart Q.height (Q.matrix.map Q.red) 0 = 0
  funext x
  have h := congrFun (Q.atState_vecMul_levelPart_zero (Q.combination r) (Q.vertex x)) ⟨x, rfl⟩
  rw [atState_combination, redVec_vecMul] at h
  refine h.trans ?_
  show Q.red (Q.diff (Q.vertex x) (∑ i, r (Q.vertex x) i • Q.gen (Q.vertex x) i) ⟨x, rfl⟩) = 0
  simp [(Q.free _).cycle]

/-- A combination is an image of level zero exactly when its chain vanishes. -/
theorem combination_eq_vecMul_iff (r : D.State → Fin m → R) :
    (∃ b, Q.combination r = b ᵥ* levelPart Q.height (Q.matrix.map Q.red) 0) ↔
      Q.pageChain r = 0 := by
  rw [exists_vecMul_iff, pageChain_eq_zero_iff]
  exact forall_congr' fun s => by rw [atState_combination, red_mem_iff]

/-- The cycles of level zero are combinations up to images of level zero. -/
theorem exists_combination {v : σ → R₀}
    (hv : v ∈ levelCycles Q.height (Q.matrix.map Q.red) (ZMod 2)) :
    ∃ r, ∃ b, v - Q.combination r = b ᵥ* levelPart Q.height (Q.matrix.map Q.red) 0 := by
  have hc : ∀ s, Q.atState s v ᵥ* stateBlock Q.vertex (Q.matrix.map Q.red) s s = 0 := fun s => by
    rw [← atState_vecMul_levelPart_zero, show v ᵥ* levelPart Q.height _ 0 = 0 from hv, map_zero]
  choose r b hb using fun s => Q.exists_red_sub_mem (hc s)
  refine ⟨r, (Q.exists_vecMul_iff _).2 fun s => ⟨b s, ?_⟩⟩
  rw [map_sub, atState_combination, hb]

/-- The coefficients of the image under level one. -/
noncomputable def stepMap (ρ : D.State → D.Crossing → Matrix (Fin m) (Fin m) R) :
    (D.State → Fin m → R) →ₗ[ZMod 2] (D.State → Fin m → R) where
  toFun r t k := ∑ c, if t c = true then (r (update t c false) ᵥ* ρ (update t c false) c) k else 0
  map_add' r r' := funext fun t => funext fun k => by
    simp only [Pi.add_apply, Matrix.add_vecMul, ← sum_add_distrib]
    exact sum_congr rfl fun c _ => by split_ifs <;> simp
  map_smul' a r := funext fun t => funext fun k => by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_sum]
    exact sum_congr rfl fun c _ => by split_ifs <;> simp [Matrix.smul_vecMul]

variable {ρ : D.State → D.Crossing → Matrix (Fin m) (Fin m) R}

/-- Level one carries a combination to the combination of the stepped coefficients. -/
theorem combination_vecMul_levelPart_one
    (hρ : ∀ s c, s c = false → ∀ i, Q.edge s (update s c true) (Q.gen s i) -
      ∑ k, ρ s c i k • Q.gen (update s c true) k ∈ LinearMap.range (Q.diff (update s c true)))
    (r : D.State → Fin m → R) :
    ∃ b, Q.combination r ᵥ* levelPart Q.height (Q.matrix.map Q.red) 1 -
        Q.combination (stepMap ρ r) = b ᵥ* levelPart Q.height (Q.matrix.map Q.red) 0 := by
  classical
  have hedge : ∀ t c, t c = true → ∃ b : {x // Q.vertex x = t} → R,
      Q.diff t b = Q.edge (update t c false) t
          (∑ i, r (update t c false) i • Q.gen (update t c false) i) -
        ∑ k, (r (update t c false) ᵥ* ρ (update t c false) c) k • Q.gen t k := by
    intro t c hc
    have hback : update (update t c false) c true = t := by rw [update_idem, ← hc, update_eq_self]
    have h := Q.edge_sum_smul_sub (update_self ..) (hρ _ c (update_self ..))
      (r (update t c false)) (v := ∑ i, r (update t c false) i • Q.gen (update t c false) i)
      (by rw [sub_self]; exact zero_mem _)
    rw [hback] at h
    exact h
  choose! b hb using hedge
  refine (Q.exists_vecMul_iff _).2 fun t =>
    ⟨Q.redVec t (∑ c, if t c = true then b t c else 0), ?_⟩
  rw [redVec_vecMul, map_sub, atState_vecMul_levelPart_one, atState_combination]
  change Q.redVec t (Q.diff t _) = _
  have hstep : ∑ k, stepMap ρ r t k • Q.gen t k = ∑ c, if t c = true then
      ∑ k, (r (update t c false) ᵥ* ρ (update t c false) c) k • Q.gen t k else 0 := by
    simp only [stepMap, LinearMap.coe_mk, AddHom.coe_mk, sum_smul]
    rw [sum_comm]
    exact sum_congr rfl fun c _ => by split_ifs <;> simp
  rw [hstep, map_sum, map_sum, map_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  split_ifs with hc
  · rw [hb t c hc, map_sub, atState_combination, redVec_vecMul]
    rfl
  · simp

/-- Reduced Khovanov's differential over two elements as a matrix. -/
noncomputable abbrev reducedMatrix (D : PD) (pt : D.Edge) :
    Matrix (ReducedState D pt) (ReducedState D pt) (ZMod 2) :=
  Matrix.of fun x y => (reducedIncidence D pt x y : ZMod 2)

/-- The weight that Khovanov's differential keeps and the higher terms raise. -/
noncomputable def weight (x : ReducedState D pt × Fin m) : ℕ :=
  2 * (∑ a, (x.1.1.label a).toNat) +
    ((univ.sup fun s : D.State =>
        Fintype.card (D.Circle s) + (univ.filter fun c => s c = true).card) -
      (Fintype.card (D.Circle x.1.1.state) +
        (univ.filter fun c => x.1.1.state c = true).card))

/-- **The bound for gauged generators.** -/
theorem finite_and_finrank_of_gauged
    (hρ : ∀ s c, s c = false → ∀ i, Q.edge s (update s c true) (Q.gen s i) -
      ∑ k, ρ s c i k • Q.gen (update s c true) k ∈ LinearMap.range (Q.diff (update s c true)))
    (hlow : ∀ s c, s c = false → ∀ i k (ℓ : D.Circle (update s c true) → Bool),
      ℓ (D.circleOf (update s c true) pt) = false →
      ∑ a, (ℓ a).toNat ≤ (if IsSplit s c then 1 else 0) →
      coeff (labelExp ℓ) (rename (D.circleOf (update s c true)) (Q.squareFree (ρ s c i k))) =
        if i = k then coeff (labelExp ℓ) (rename (D.circleOf (update s c true))
          (edgeFactor (D.circleOf s) (D.edgeOf (c, 0)) (D.edgeOf (c, 2)))) else 0) :
    Module.Finite (ZMod 2)
        (homologyIn ((Q.matrix.map Q.red).vecMulLinear.restrictScalars (ZMod 2)) ⊤ ⊤) ∧
      Module.finrank (ZMod 2)
          (homologyIn ((Q.matrix.map Q.red).vecMulLinear.restrictScalars (ZMod 2)) ⊤ ⊤) ≤
        m * Module.finrank (ZMod 2) (homologyIn (reducedDifferential (ZMod 2) D pt) ⊤ ⊤) := by
  classical
  set J := ReducedState D pt × Fin m
  obtain ⟨e, he⟩ : ∃ e : ∀ s : D.State, D.Circle s → D.Edge, ∀ s C, D.circleOf s (e s C) = C :=
    ⟨fun s => (D.circleOf_surjective s).hasRightInverse.choose,
      fun s => (D.circleOf_surjective s).hasRightInverse.choose_spec⟩
  -- a monomial of every label and its lift
  let mon : ReducedState D pt → MvPolynomial D.Edge (ZMod 2) := fun x =>
    ∏ C, X (e x.1.state C) ^ (x.1.label C).toNat
  choose lft hlft using fun x : ReducedState D pt =>
    Q.exists_point_eq (MvPolynomial.map Polynomial.C (mon x))
  have hlftmem : ∀ x s, rename (D.circleOf s) (Q.squareFree (lft x)) -
      rename (D.circleOf s) (mon x) ∈
        squareIdeal (ZMod 2) (D.Circle s) ⊔ Ideal.span {X (D.circleOf s pt)} := fun x s => by
    have h := Q.squareFree_sub_mem (s := s) (hlft x s)
    have hcc : (Polynomial.constantCoeff (R := ZMod 2)).comp Polynomial.C = RingHom.id _ :=
      RingHom.ext fun a => by simp
    rwa [← MvPolynomial.map_rename, MvPolynomial.map_map, hcc, MvPolynomial.map_id] at h
  have hmon : ∀ x, rename (D.circleOf x.1.state) (mon x) = monomial (labelExp x.1.label) 1 :=
    fun x => by
      rw [monomial_labelExp, map_prod]
      exact prod_congr rfl fun C _ => by rw [map_pow, rename_X, he]
  have hmonhom : ∀ x, (mon x).IsHomogeneous (∑ C, (x.1.label C).toNat) := fun x =>
    IsHomogeneous.prod _ _ _ fun C _ => by simpa using (isHomogeneous_X _ _).pow _
  let rfam : J → D.State → Fin m → R := fun x s j =>
    if s = x.1.1.state ∧ j = x.2 then lft x.1 else 0
  -- the label chain of one monomial
  have hsingle : ∀ x : ReducedState D pt,
      CharTwoKhovanov.labelChain pt (fun s => if s = x.1.state then mon x else 0) =
        Pi.single x 1 := by
    intro x
    funext y
    show coeff (labelExp y.1.label)
      (rename (D.circleOf y.1.state) (if y.1.state = x.1.state then mon x else 0)) = _
    by_cases hyx : y = x
    · subst hyx
      rw [if_pos rfl, hmon, coeff_monomial, if_pos rfl, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hyx]
      by_cases hs : y.1.state = x.1.state
      · rw [if_pos hs]
        obtain ⟨⟨t, ℓ'⟩, hℓ'⟩ := y
        obtain ⟨⟨s, ℓ⟩, hℓ⟩ := x
        dsimp only at hs
        subst hs
        refine (congrArg (coeff (labelExp ℓ')) (hmon ⟨⟨t, ℓ⟩, hℓ⟩)).trans ?_
        rw [coeff_monomial, if_neg]
        exact fun h => hyx (by cases labelExp_injective h; rfl)
      · rw [if_neg hs, map_zero, coeff_zero]
  have hrfam : ∀ x, Q.pageChain (rfam x) = Pi.single x 1 := by
    intro x
    funext y
    rw [pageChain_apply]
    by_cases hy2 : y.2 = x.2
    · by_cases hys : y.1.1.state = x.1.1.state
      · have h := congrFun (hsingle x.1) y.1
        change coeff _ (rename _ (if _ then _ else _)) = _ at h
        rw [if_pos hys] at h
        have h2 := (mem_sup_span_X_iff _ _).1 (hlftmem x.1 y.1.1.state) y.1.1.label y.1.2
        rw [coeff_sub, sub_eq_zero] at h2
        rw [show rfam x y.1.1.state y.2 = lft x.1 from if_pos ⟨hys, hy2⟩, h2, h]
        by_cases hxy : y.1 = x.1
        · rw [hxy, Pi.single_eq_same, show y = x from Prod.ext hxy hy2, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hxy, Pi.single_eq_of_ne fun h => hxy (by rw [h])]
      · rw [show rfam x y.1.1.state y.2 = 0 from if_neg fun h => hys h.1, map_zero, map_zero,
          coeff_zero, Pi.single_eq_of_ne fun h => hys (by rw [h])]
    · rw [show rfam x y.1.1.state y.2 = 0 from if_neg fun h => hy2 h.2, map_zero, map_zero,
        coeff_zero, Pi.single_eq_of_ne fun h => hy2 (by rw [h])]
  let sec : (J → ZMod 2) →ₗ[ZMod 2] (D.State → Fin m → R) :=
    ∑ x, (LinearMap.proj x : (J → ZMod 2) →ₗ[ZMod 2] ZMod 2).smulRight (rfam x)
  have hsec : ∀ f, Q.pageChain (sec f) = f := fun f => by
    simp only [sec, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      map_sum, map_smul, hrfam]
    funext y
    rw [Finset.sum_apply, Fintype.sum_eq_single y fun x hx => by simp [hx.symm]]
    simp
  -- the cycles of level zero onto the chains of the page
  have hrep : ∀ v : levelCycles Q.height (Q.matrix.map Q.red) (ZMod 2),
      ∃ r, ∃ b, (v : σ → R₀) - Q.combination r =
        b ᵥ* levelPart Q.height (Q.matrix.map Q.red) 0 := fun v => Q.exists_combination v.2
  choose rep hrepb using hrep
  have hwell : ∀ (v : levelCycles Q.height (Q.matrix.map Q.red) (ZMod 2)) r,
      (∃ b, (v : σ → R₀) - Q.combination r = b ᵥ* levelPart Q.height (Q.matrix.map Q.red) 0) →
        Q.pageChain (rep v) = Q.pageChain r := by
    rintro v r ⟨b, hb⟩
    obtain ⟨b', hb'⟩ := hrepb v
    rw [← sub_eq_zero, ← map_sub, ← combination_eq_vecMul_iff]
    exact ⟨b - b', by rw [map_sub, Matrix.sub_vecMul, ← hb, ← hb']; abel⟩
  let Φ : levelCycles Q.height (Q.matrix.map Q.red) (ZMod 2) →ₗ[ZMod 2] (J → ZMod 2) :=
    { toFun := fun v => Q.pageChain (rep v)
      map_add' := fun v w => by
        obtain ⟨b, hb⟩ := hrepb v
        obtain ⟨b', hb'⟩ := hrepb w
        rw [← map_add, hwell (v + w) (rep v + rep w) ⟨b + b', by
          rw [map_add, Matrix.add_vecMul, ← hb, ← hb', Submodule.coe_add]; abel⟩]
      map_smul' := fun a v => by
        obtain ⟨b, hb⟩ := hrepb v
        rw [RingHom.id_apply, ← map_smul, hwell (a • v) (a • rep v) ⟨a • b, by
          rw [map_smul, Matrix.smul_vecMul, ← hb, Submodule.coe_smul, smul_sub]⟩] }
  have hΦ : ∀ r, Φ ⟨_, Q.combination_mem r⟩ = Q.pageChain r := fun r =>
    hwell _ r ⟨0, by rw [sub_self, Matrix.zero_vecMul]⟩
  let E : Matrix J J (ZMod 2) := Matrix.of fun x y => Q.pageChain (stepMap ρ (rfam x)) y
  -- entries of the page
  have hentry : ∀ (x y : J), E x y = ∑ c, if y.1.1.state c = true ∧
      update y.1.1.state c false = x.1.1.state then
        coeff (labelExp y.1.1.label) (rename (D.circleOf y.1.1.state) (mon x.1) *
          rename (D.circleOf y.1.1.state) (Q.squareFree (ρ x.1.1.state c x.2 y.2))) else 0 := by
    intro x y
    show Q.pageChain (stepMap ρ (rfam x)) y = _
    rw [pageChain_apply]
    simp only [stepMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum, coeff_sum]
    refine sum_congr rfl fun c _ => ?_
    by_cases hc : y.1.1.state c = true ∧ update y.1.1.state c false = x.1.1.state
    · rw [if_pos hc, if_pos hc.1, hc.2]
      have hvec : (rfam x x.1.1.state ᵥ* ρ x.1.1.state c) y.2 =
          lft x.1 * ρ x.1.1.state c x.2 y.2 := by
        simp [Matrix.vecMul, dotProduct, rfam, ite_mul]
      rw [hvec, map_mul, map_mul, ← sub_eq_zero, ← coeff_sub, ← sub_mul]
      exact (mem_sup_span_X_iff _ _).1 (Ideal.mul_mem_right _ _ (hlftmem x.1 y.1.1.state))
        y.1.1.label y.1.2
    · rw [if_neg hc]
      by_cases hc1 : y.1.1.state c = true
      · rw [if_pos hc1]
        have hne : update y.1.1.state c false ≠ x.1.1.state := fun h => hc ⟨hc1, h⟩
        have hzero : rfam x (update y.1.1.state c false) = 0 := funext fun j =>
          if_neg fun h => hne h.1
        rw [hzero, Matrix.zero_vecMul, Pi.zero_apply, map_zero, map_zero, coeff_zero]
      · rw [if_neg hc1, map_zero, map_zero, coeff_zero]
  have hheight : ∀ (x y : J), E x y ≠ 0 →
      (univ.filter fun c => y.1.1.state c = true).card =
        (univ.filter fun c => x.1.1.state c = true).card + 1 := by
    intro x y hxy
    rw [hentry] at hxy
    obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero hxy
    obtain ⟨hc1, hc2⟩ : y.1.1.state c = true ∧ update y.1.1.state c false = x.1.1.state := by
      by_contra h; exact hc (if_neg h)
    have h := stateHeight_update (s := x.1.1.state) (c := c) (by rw [← hc2]; exact update_self ..)
    rw [show update x.1.1.state c true = y.1.1.state by
      rw [← hc2, update_idem, ← hc1, update_eq_self], stateHeight, stateHeight] at h
    omega
  have hsurjΦ : Surjective Φ := fun f => ⟨⟨_, Q.combination_mem (sec f)⟩, (hΦ _).trans (hsec f)⟩
  have hind : ∀ v : levelCycles Q.height (Q.matrix.map Q.red) (ZMod 2), ∀ hmem :
      (v : σ → R₀) ᵥ* levelPart Q.height (Q.matrix.map Q.red) 1 ∈
        levelCycles Q.height (Q.matrix.map Q.red) (ZMod 2), Φ ⟨_, hmem⟩ = Φ v ᵥ* E := by
    intro v hmem
    obtain ⟨b, hb⟩ := hrepb v
    obtain ⟨b', hb'⟩ := Q.combination_vecMul_levelPart_one hρ (rep v)
    have h01 := (levelPart_mul_levelPart (fun x y => Q.height_le x y) Q.map_mul_self).2.1
    show Q.pageChain (rep ⟨_, hmem⟩) = _
    rw [hwell ⟨_, hmem⟩ (stepMap ρ (rep v))
      ⟨-(b ᵥ* levelPart Q.height (Q.matrix.map Q.red) 1) + b', by
      rw [Matrix.add_vecMul, ← hb', Matrix.neg_vecMul, Matrix.vecMul_vecMul,
        eq_neg_of_add_eq_zero_right h01, Matrix.vecMul_neg, neg_neg, ← Matrix.vecMul_vecMul,
        ← hb, Matrix.sub_vecMul]
      abel⟩]
    -- the induced map does not depend on the coefficients
    have hzero : ∀ r, Q.pageChain r = 0 → Q.pageChain (stepMap ρ r) = 0 := by
      intro r hr
      obtain ⟨c, hc⟩ := (Q.combination_eq_vecMul_iff r).2 hr
      obtain ⟨c', hc'⟩ := Q.combination_vecMul_levelPart_one hρ r
      refine (Q.combination_eq_vecMul_iff _).1
        ⟨-(c ᵥ* levelPart Q.height (Q.matrix.map Q.red) 1) - c', ?_⟩
      rw [Matrix.sub_vecMul, ← hc', Matrix.neg_vecMul, Matrix.vecMul_vecMul,
        eq_neg_of_add_eq_zero_right h01, Matrix.vecMul_neg, neg_neg, ← Matrix.vecMul_vecMul,
        ← hc, sub_sub_cancel]
    have h := hzero (rep v - sec (Q.pageChain (rep v))) (by rw [map_sub, hsec, sub_self])
    rw [map_sub, map_sub, sub_eq_zero] at h
    rw [h]
    simp only [sec, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      map_sum, map_smul]
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  have hbdry : ∀ v : levelCycles Q.height (Q.matrix.map Q.red) (ZMod 2),
      (∃ b, (v : σ → R₀) = b ᵥ* levelPart Q.height (Q.matrix.map Q.red) 0) → Φ v = 0 := by
    intro v hv
    obtain ⟨b, hb⟩ := hv
    show Q.pageChain (rep v) = 0
    rw [hwell v 0 ⟨b, by rw [map_zero, sub_zero, hb]⟩, map_zero]
  obtain ⟨hfin, hle⟩ := finite_and_finrank_homologyIn_le (k := ZMod 2) (h := Q.height)
    (A := Q.matrix.map Q.red) (fun x y => Q.height_le x y)
    (fun x : J => (univ.filter fun c => x.1.1.state c = true).card) Q.map_mul_self Φ
    hsurjΦ
    (fun v hv => by
      obtain ⟨b, hb⟩ := (Q.combination_eq_vecMul_iff (rep v)).2 hv
      obtain ⟨b', hb'⟩ := hrepb v
      exact ⟨b + b', by rw [Matrix.add_vecMul, ← hb, ← hb']; abel⟩)
    (fun v p hv x hx => by
      by_contra hne
      refine hx ?_
      have hz : Q.atState x.1.1.state v.1 = 0 := funext fun z => by
        by_contra h
        exact hne ((show Q.height z.1 = (univ.filter fun c => x.1.1.state c = true).card by
          rw [height, z.2]).symm.trans (hv z.1 h))
      obtain ⟨b, hb⟩ := hrepb v
      have h := congrArg (Q.atState x.1.1.state) hb
      rw [map_sub, hz, zero_sub, atState_combination, atState_vecMul_levelPart_zero,
        neg_eq_iff_eq_neg, ← Matrix.neg_vecMul] at h
      show Q.pageChain (rep v) x = 0
      rw [pageChain_apply]
      exact (mem_sup_span_X_iff _ _).1 ((Q.red_mem_iff _).1 ⟨_, h.symm⟩ x.2) _ x.1.2)
    E hheight hind hbdry
  refine ⟨hfin, hle.trans ?_⟩
  -- the entries against Khovanov's differential
  let z : D.State → D.Crossing → MvPolynomial D.Edge (ZMod 2) := fun s c =>
    edgeFactor (D.circleOf s) (D.edgeOf (c, 0)) (D.edgeOf (c, 2))
  have hzhom : ∀ s c, (rename (D.circleOf (update s c true)) (z s c)).IsHomogeneous
      (if IsSplit s c then 1 else 0) := fun s c => by
    simp only [z, edgeFactor]
    by_cases hsp : IsSplit s c
    · rw [if_pos hsp, if_pos hsp, map_add, rename_X, rename_X]
      exact (isHomogeneous_X _ _).add (isHomogeneous_X _ _)
    · rw [if_neg hsp, if_neg hsp, map_one]
      exact isHomogeneous_one _ _
  have hK : ∀ x y, reducedMatrix D pt x y = ∑ c, if y.1.state c = true ∧
      update y.1.state c false = x.1.state then
        coeff (labelExp y.1.label) (rename (D.circleOf y.1.state) (mon x) *
          rename (D.circleOf y.1.state) (z x.1.state c)) else 0 := by
    intro x y
    have h := CharTwoKhovanov.labelChain_edges z (fun s c _ => hzhom s c)
      (fun s c hc r hr => rename_mul_edgeFactor_mem (CharTwoKhovanov.mergeOrSplit s c hc)
        (D.circleOf_surjective s) r hr)
      (fun s c hc hmem => by
        simp only [z, edgeFactor] at hmem
        by_cases hsp : IsSplit s c
        · obtain ⟨hab, -⟩ := (CharTwoKhovanov.mergeOrSplit s c hc).split hsp
          rw [if_pos hsp, map_add, rename_X, rename_X] at hmem
          have h0 := CharTwoKhovanov.eq_zero_of_isHomogeneous_one_of_mem
            ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)) hmem
          have h1 := congrArg (coeff (Finsupp.single
            (D.circleOf (update s c true) (D.edgeOf (c, 0))) 1)) h0
          simp [coeff_X, Finsupp.single_left_inj, hab.symm] at h1
        · rw [if_neg hsp, map_one] at hmem
          have h0 := eq_zero_of_C_mem (r := (1 : ZMod 2)) (by simpa using hmem)
          exact one_ne_zero h0)
      pt fun s => if s = x.1.state then mon x else 0
    rw [hsingle] at h
    have h' := congrFun h y
    rw [show reducedDifferential (ZMod 2) D pt (Pi.single x 1) y = reducedMatrix D pt x y by
      show (Pi.single x 1 ᵥ* reducedMatrix D pt) y = _
      rw [Matrix.single_one_vecMul]; rfl] at h'
    rw [← h']
    show coeff (labelExp y.1.label) (rename (D.circleOf y.1.state) (∑ c, _)) = _
    rw [map_sum, coeff_sum]
    refine sum_congr rfl fun c _ => ?_
    by_cases hc1 : y.1.state c = true
    · by_cases hc2 : update y.1.state c false = x.1.state
      · simp only [hc1, hc2, and_self, if_true, map_mul]
      · simp only [hc1, hc2, and_false, if_true, if_false, zero_mul, map_zero, coeff_zero]
    · simp [hc1]
  -- compare at one edge
  have hcmp : ∀ (x y : J) c, y.1.1.state c = true ∧ update y.1.1.state c false = x.1.1.state →
      (coeff (labelExp y.1.1.label) (rename (D.circleOf y.1.1.state) (mon x.1) *
          rename (D.circleOf y.1.1.state) (Q.squareFree (ρ x.1.1.state c x.2 y.2))) ≠ 0 →
        weight x ≤ weight y) ∧
      (weight y = weight x →
        coeff (labelExp y.1.1.label) (rename (D.circleOf y.1.1.state) (mon x.1) *
            rename (D.circleOf y.1.1.state) (Q.squareFree (ρ x.1.1.state c x.2 y.2))) =
          coeff (labelExp y.1.1.label) (rename (D.circleOf y.1.1.state) (mon x.1) *
            rename (D.circleOf y.1.1.state) (z x.1.1.state c)) *
              (if x.2 = y.2 then 1 else 0)) ∧
      (weight y ≠ weight x →
        coeff (labelExp y.1.1.label) (rename (D.circleOf y.1.1.state) (mon x.1) *
          rename (D.circleOf y.1.1.state) (z x.1.1.state c)) = 0) := by
    rintro ⟨⟨⟨s, ℓ⟩, hℓ⟩, i⟩ ⟨⟨⟨t, ℓ'⟩, hℓ'⟩, k⟩ c ⟨hc1, hc2⟩
    have hsc : s c = false := by
      have h : s = update t c false := hc2.symm
      rw [h]; exact update_self ..
    obtain rfl : t = update s c true := by
      have h : s = update t c false := hc2.symm
      rw [h, update_idem, ← hc1, update_eq_self]
    set a := ∑ C, (ℓ C).toNat with ha
    set b := ∑ C, (ℓ' C).toNat with hb
    set n := if IsSplit s c then 1 else 0 with hn
    have hwt : weight ((⟨⟨update s c true, ℓ'⟩, hℓ'⟩, k) : J) + 2 * a + 2 * n =
        weight ((⟨⟨s, ℓ⟩, hℓ⟩, i) : J) + 2 * b := by
      have h1 := card_update (D := D) hsc
      have h2 := stateHeight_update hsc
      rw [stateHeight, stateHeight] at h2
      have h3 : Fintype.card (D.Circle (update s c true)) +
          (univ.filter fun j => update s c true j = true).card ≤
            univ.sup fun s : D.State =>
              Fintype.card (D.Circle s) + (univ.filter fun c => s c = true).card :=
        le_sup (f := fun s : D.State =>
          Fintype.card (D.Circle s) + (univ.filter fun c => s c = true).card) (mem_univ _)
      simp only [weight, ← ha, ← hb]
      omega
    set f := rename (D.circleOf (update s c true)) (mon ⟨⟨s, ℓ⟩, hℓ⟩) with hf
    have hfhom : f.IsHomogeneous a := (hmonhom _).rename_isHomogeneous
    have hlow' : ∀ ℓ'' : D.Circle (update s c true) → Bool,
        ℓ'' (D.circleOf (update s c true) pt) = false → ∑ C, (ℓ'' C).toNat ≤ n →
        coeff (labelExp ℓ'') (rename (D.circleOf (update s c true)) (Q.squareFree (ρ s c i k))) =
          coeff (labelExp ℓ'')
            (if i = k then rename (D.circleOf (update s c true)) (z s c) else 0) := by
      intro ℓ'' h1 h2
      rw [hlow s c hsc i k ℓ'' h1 h2]
      split_ifs with h <;> simp [z]
    have hhigh : b ≠ a + n → coeff (labelExp ℓ')
        (f * rename (D.circleOf (update s c true)) (z s c)) = 0 := fun h =>
      coeff_labelExp_eq_zero (hfhom.mul (hzhom s c)) h
    refine ⟨fun hne => ?_, fun hw => ?_, fun hw => hhigh fun h => hw (by omega)⟩
    · by_contra hlt
      refine hne ?_
      show coeff (labelExp ℓ') (f * _) = 0
      rw [coeff_mul_labelExp_congr hfhom hlow' hℓ' (show b ≤ a + n by omega)]
      split_ifs
      · exact hhigh (by omega)
      · rw [mul_zero, coeff_zero]
    · show coeff (labelExp ℓ') (f * _) = coeff (labelExp ℓ') (f * _) * _
      rw [coeff_mul_labelExp_congr hfhom hlow' hℓ' (show b ≤ a + n by omega)]
      by_cases hik : i = k <;> simp [hik]
  have hup : ∀ x y : J, E x y ≠ 0 → weight x ≤ weight y := by
    intro x y hxy
    rw [hentry] at hxy
    obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero hxy
    by_cases h : y.1.1.state c = true ∧ update y.1.1.state c false = x.1.1.state
    · rw [if_pos h] at hc
      exact (hcmp x y c h).1 hc
    · exact absurd (if_neg h) hc
  have hlevel : Matrix.heightPart weight weight 0 E =
      reducedMatrix D pt ⊗ₖ (1 : Matrix (Fin m) (Fin m) (ZMod 2)) := by
    ext x y
    rw [Matrix.heightPart_apply, add_zero, Matrix.kroneckerMap_apply, Matrix.one_apply, hK, hentry,
      sum_mul]
    by_cases hw : weight y = weight x
    · rw [if_pos hw]
      refine sum_congr rfl fun c _ => ?_
      by_cases h : y.1.1.state c = true ∧ update y.1.1.state c false = x.1.1.state
      · rw [if_pos h, if_pos h]
        exact (hcmp x y c h).2.1 hw
      · rw [if_neg h, if_neg h, zero_mul]
    · rw [if_neg hw]
      refine (sum_eq_zero fun c _ => ?_).symm
      by_cases h : y.1.1.state c = true ∧ update y.1.1.state c false = x.1.1.state
      · rw [if_pos h, (hcmp x y c h).2.2 hw, zero_mul]
      · rw [if_neg h, zero_mul]
  -- the page squares to zero
  have hKK : reducedMatrix D pt * reducedMatrix D pt = 0 := by
    refine Matrix.ext fun x y => ?_
    have h := congrFun (reducedDifferential_reducedDifferential (R := ZMod 2) (D := D) (p := pt)
      D.isPlanar (Pi.single x 1)) y
    change ((Pi.single x 1 ᵥ* reducedMatrix D pt) ᵥ* reducedMatrix D pt) y = _ at h
    rw [Matrix.vecMul_vecMul, Matrix.single_one_vecMul] at h
    exact h
  have hEE : E * E = 0 :=
    page_mul_self (fun x y => Q.height_le x y) Q.map_mul_self Φ hsurjΦ E hind hbdry
  refine (finrank_homologyIn_le_heightPart weight E hEE hup).trans ?_
  rw [hlevel]
  have e1 := finrank_homologyIn_add
    (f := (reducedMatrix D pt ⊗ₖ (1 : Matrix (Fin m) (Fin m) (ZMod 2))).vecMulLinear)
    (LinearMap.ext fun v => by
      simp [Matrix.vecMul_vecMul, ← Matrix.mul_kronecker_mul, hKK])
  have e2 := finrank_homologyIn_add (f := (reducedMatrix D pt).vecMulLinear)
    (LinearMap.ext fun v => by simp [Matrix.vecMul_vecMul, hKK])
  rw [finrank_range_kronecker_one] at e1
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm (Fintype.card _) m, ← e2] at e1
  have e3 : Module.finrank (ZMod 2) (homologyIn (reducedDifferential (ZMod 2) D pt) ⊤ ⊤) =
      Module.finrank (ZMod 2) (homologyIn (reducedMatrix D pt).vecMulLinear ⊤ ⊤) := rfl
  rw [e3]
  rw [mul_add, ← mul_assoc 2 m, ← mul_assoc m 2, mul_comm m 2] at e1
  omega

/-- **The bound.**  The homology of a point cube at `t = 0` is at most `m` times reduced Khovanov
homology over two elements. -/
theorem finite_and_finrank_homologyIn_le :
    Module.Finite (ZMod 2)
        (homologyIn ((Q.matrix.map Q.red).vecMulLinear.restrictScalars (ZMod 2)) ⊤ ⊤) ∧
      Module.finrank (ZMod 2)
          (homologyIn ((Q.matrix.map Q.red).vecMulLinear.restrictScalars (ZMod 2)) ⊤ ⊤) ≤
        m * Module.finrank (ZMod 2) (homologyIn (reducedDifferential (ZMod 2) D pt) ⊤ ⊤) := by
  obtain ⟨g, hg, ρ, hρ⟩ := Q.exists_gauged
  exact finite_and_finrank_of_gauged { Q with gen := g, free := hg }
    (fun s c hc i => (hρ s c hc i).1) fun s c hc i k ℓ => (hρ s c hc i).2 k ℓ

/-- **The bound by all the bidegrees of reduced Khovanov homology.** -/
theorem finrank_homologyIn_le_directSum (o : D.Orientation) :
    Module.finrank (ZMod 2)
        (homologyIn ((Q.matrix.map Q.red).vecMulLinear.restrictScalars (ZMod 2)) ⊤ ⊤) ≤
      m * Module.finrank (ZMod 2)
        (⨁ hq : ℤ × ℤ, reducedHomology (ZMod 2) D o pt hq.1 hq.2) := by
  refine Q.finite_and_finrank_homologyIn_le.2.trans (le_of_eq ?_)
  obtain ⟨e⟩ := nonempty_directSum_reducedHomology_equiv_total pt (ZMod 2) o
  rw [e.finrank_eq]
  have hc : cyclesIn (reducedDifferential (ZMod 2) D pt) ⊤ =
      LinearMap.ker (reducedDifferential (ZMod 2) D pt) := inf_top_eq _
  refine congrArg (m * ·) (LinearEquiv.finrank_eq
    (Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hc) ?_))
  ext ⟨x, hx⟩
  constructor
  · rintro ⟨y, hy, hyx⟩
    rw [boundariesIn, Submodule.map_top] at hy
    have h := congrArg Subtype.val hyx
    rw [Submodule.submoduleOf, Submodule.mem_comap]
    have h' : y.1 = x := h
    show x ∈ LinearMap.range (reducedDifferential (ZMod 2) D pt)
    rw [← h']
    exact hy
  · intro h
    rw [Submodule.submoduleOf, Submodule.mem_comap] at h
    refine ⟨⟨x, hc.symm ▸ hx⟩, ?_, Subtype.ext rfl⟩
    rw [boundariesIn, Submodule.map_top]
    exact h

end PointCube

end FarFloer.KhovanovRank
