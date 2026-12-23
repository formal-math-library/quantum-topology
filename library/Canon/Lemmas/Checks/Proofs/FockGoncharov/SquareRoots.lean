import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IA.FlipScalars

/-!
# The canonical map of Fock and Goncharov in square roots of the coordinates

The source computes the monodromies of a framed local system along closed paths from matrices in
the square roots `u e` of its coordinates, which lie in `SL₂`.  The canonical function
`FockGoncharov.canonicalA` of a tropical point is written without them: a monomial in the
coordinates times traces of products of other matrices.  Here the two recipes are shown to agree,
for every ribbon graph, every tropical point and every field.

## Main results

* `Checks.SquareRoots.value_sq`: the value is the product of the powers of the eigenvalues at the
  holes and of the traces of the powers of the monodromies along the other curves.
* `Checks.SquareRoots.loopMatrix_face_mulVec`: these eigenvalues are those of the monodromies around
  the holes on the framing lines.
-/

open FockGoncharov TrivalentRibbonGraph ConjectureProofs.FGDuality.IA

namespace Checks.SquareRoots

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} {K : Type*} [Field K]

/-- The matrix of a path that runs along `d` and turns left, in square roots `u` of the
coordinates. -/
def leftStep (u : E → K) (d : E × Bool) : Matrix (Fin 2) (Fin 2) K :=
  !![u d.1, u d.1; 0, (u d.1)⁻¹]

/-- The matrix of a path that runs along `d` and turns right, in square roots `u` of the
coordinates. -/
def rightStep (u : E → K) (d : E × Bool) : Matrix (Fin 2) (Fin 2) K :=
  !![u d.1, 0; (u d.1)⁻¹, (u d.1)⁻¹]

omit [DecidableEq E] in
/-- The matrices in square roots lie in `SL₂`. -/
theorem det_step (u : E → K) (hu : ∀ e, u e ≠ 0) (d : E × Bool) :
    (leftStep u d).det = 1 ∧ (rightStep u d).det = 1 := by
  simp [leftStep, rightStep, Matrix.det_fin_two, hu d.1]

omit [DecidableEq E] in
/-- The matrices in square roots are those in the coordinates times the square root. -/
theorem step_eq_smul (u : E → K) (hu : ∀ e, u e ≠ 0) (d : E × Bool) :
    leftStep u d = u d.1 • xLeftStep (fun e => u e ^ 2) d ∧
      rightStep u d = u d.1 • xRightStep (fun e => u e ^ 2) d := by
  have h : u d.1 * (u d.1 ^ 2)⁻¹ = (u d.1)⁻¹ := by
    have := hu d.1
    field_simp
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [leftStep, rightStep, xLeftStep, xRightStep, h]

/-- The matrix of a path in square roots is that in the coordinates times the square roots at its
oriented edges, the last one left out. -/
theorem pathMatrix_eq_smul (u : E → K) (hu : ∀ e, u e ≠ 0) :
    ∀ r : List (E × Bool), pathMatrix Γ (leftStep u) (rightStep u) r =
      (r.dropLast.map fun d => u d.1).prod •
        pathMatrix Γ (xLeftStep fun e => u e ^ 2) (xRightStep fun e => u e ^ 2) r
  | [] => by simp [pathMatrix]
  | [d] => by simp [pathMatrix]
  | d :: d' :: r => by
    rw [pathMatrix, pathMatrix_eq_smul u hu (d' :: r), pathMatrix, List.dropLast_cons_cons,
      List.map_cons, List.prod_cons, (step_eq_smul u hu d).1, (step_eq_smul u hu d).2]
    split_ifs <;> rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm (u d.1)]

/-- The matrix of a closed path in square roots is that in the coordinates times the square roots
at its oriented edges. -/
theorem loopMatrix_eq_smul (u : E → K) (hu : ∀ e, u e ≠ 0) (r : List (E × Bool)) :
    loopMatrix Γ (leftStep u) (rightStep u) r = (r.map fun d => u d.1).prod •
      loopMatrix Γ (xLeftStep fun e => u e ^ 2) (xRightStep fun e => u e ^ 2) r := by
  rw [loopMatrix, pathMatrix_eq_smul u hu, loopMatrix]
  cases r with
  | nil => simp
  | cons d r => rw [List.take_succ_cons, List.take_zero, List.dropLast_concat]

variable [Fintype E] (l : ATropicalPoint Γ)

/-- The square root at a strand that runs along an edge in its first direction, and `1` at the
others. -/
def weight (u : E → K) (t : (E × Bool) × ℕ) : K :=
  if t.1.2 then 1 else u t.1.1

/-- A strand and its reverse carry the square root of their edge together. -/
theorem weight_mul_srev (u : E → K) (t : (E × Bool) × ℕ) :
    weight u t * weight u (srev l t) = u t.1.1 := by
  obtain ⟨⟨e, b⟩, j⟩ := t
  cases b <;> simp [weight, srev, otherEnd]

/-- Once around a curve, in both directions, the weights are the square roots along its closed
path. -/
theorem orbitProd_weight_mul (u : E → K) {a : (E × Bool) × ℕ} (ha : a ∈ l.strands) :
    orbitProd l (weight u) a * orbitProd l (weight u) (srev l a) =
      ((l.route a).map fun d => u d.1).prod := by
  obtain ⟨P, hP, h, hmin⟩ := exists_period l ha
  have hr := route_eq_map l hP h hmin
  have hlen : (l.route a).length = P + 1 := by rw [hr, List.length_map, List.length_range]
  rw [orbitProd_srev l _ ha, orbitProd, orbitProd, hlen, prod_map_range_eq_prod_range,
    prod_map_range_eq_prod_range, ← Finset.prod_mul_distrib, hr, List.map_map]
  simp only [weight_mul_srev]
  rw [← prod_map_range_eq_prod_range]
  rfl

/-- The weights of all the strands: each edge gives its square root once for each strand along
it. -/
theorem prod_strands_weight (u : E → K) :
    ∏ t ∈ l.strands, weight u t = ∏ e, u e ^ l.width (e, false) := by
  rw [ATropicalPoint.strands, Finset.prod_biUnion]
  · rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [Fintype.prod_bool]
    simp [weight, Finset.prod_image]
  · intro d _ d' _ hd
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
    rintro _ ⟨i, _, rfl⟩ ⟨j, _, h⟩
    exact hd (congrArg Prod.fst h).symm

/-- A product over pairs of a name and a value that is given by the name is the product of the
values over the names. -/
theorem prod_image_pair {α β M : Type*} [CommMonoid M] [DecidableEq β] [DecidableEq M]
    (S : Finset α) (κ : α → β) (f : α → M) (F : β → M) (h : ∀ a ∈ S, f a = F (κ a)) :
    ∏ p ∈ S.image (fun a => (κ a, f a)), p.2 = ∏ b ∈ S.image κ, F b := by
  have e : S.image (fun a => (κ a, f a)) = (S.image κ).image fun b => (b, F b) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun a ha => by simp [h a ha]
  rw [e, Finset.prod_image]
  exact fun b _ b' _ hb => congrArg Prod.fst hb

/-- A function that is constant where the names agree is given by the names. -/
theorem exists_eq_of_forall_eq {α β M : Type*} [Nonempty M] (S : Finset α) (κ : α → β) (f : α → M)
    (h : ∀ a ∈ S, ∀ b ∈ S, κ a = κ b → f a = f b) : ∃ F : β → M, ∀ a ∈ S, f a = F (κ a) := by
  classical
  refine ⟨fun b => if hb : ∃ a ∈ S, κ a = b then f hb.choose else Classical.arbitrary M,
    fun a ha => ?_⟩
  have hb : ∃ a' ∈ S, κ a' = κ a := ⟨a, ha, rfl⟩
  simp only [dif_pos hb]
  exact h a ha _ hb.choose_spec.1 hb.choose_spec.2.symm

/-- The monomial of the canonical function, in square roots of the coordinates: each edge counts
the strands along it and the loops around the holes on its two sides. -/
theorem prod_sq_zpow_coord (u : E → K) (hu : ∀ e, u e ≠ 0) (w : Γ.Hole → ℤ)
    (hw : ∀ d, l.loopWeight d = w (Γ.hole d)) :
    ∏ e, (u e ^ 2) ^ l.coord e =
      (∏ h : Γ.Hole, (∏ d with Γ.hole d = h, u d.1) ^ w h) * ∏ e, u e ^ l.width (e, false) := by
  have h₁ : ∏ h : Γ.Hole, (∏ d with Γ.hole d = h, u d.1) ^ w h =
      ∏ d : E × Bool, u d.1 ^ l.loopWeight d := by
    rw [← Finset.prod_fiberwise Finset.univ Γ.hole]
    refine Finset.prod_congr rfl fun h _ => ?_
    rw [← Finset.prod_zpow]
    refine Finset.prod_congr rfl fun d hd => ?_
    rw [hw d, (Finset.mem_filter.1 hd).2]
  rw [h₁, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  have h₂ := width_add_loopWeight l (e, false)
  have h₃ : otherEnd (e, false) = (e, true) := rfl
  rw [h₃] at h₂
  rw [Fintype.prod_bool, ← zpow_natCast (u e) (l.width _), ← zpow_natCast (u e) 2, ← zpow_mul,
    ← zpow_add₀ (hu e), ← zpow_add₀ (hu e)]
  congr 1
  push_cast
  linarith

open Classical in
/-- **The canonical function in square roots of the coordinates**, as the source computes it.  At
the point with the coordinates `u e ^ 2` the value for a tropical point is the product of the
powers of the numbers `∏ u d`, `d` running around a hole, to the weight `w` of the loop around this
hole, and of the traces of the powers of the monodromies in `SL₂` along the other curves, one for
each class of parallel curves, to the number of these curves. -/
theorem value_sq (u : E → K) (hu : ∀ e, u e ≠ 0) (w : Γ.Hole → ℤ)
    (hw : ∀ d, l.loopWeight d = w (Γ.hole d)) :
    l.value (fun e => u e ^ 2) =
      (∏ h : Γ.Hole, (∏ d with Γ.hole d = h, u d.1) ^ w h) *
        ∏ p ∈ l.strands.image fun s => (routeClass (l.route s),
          Matrix.trace (loopMatrix Γ (leftStep u) (rightStep u) (l.route s) ^ l.mult s)), p.2 := by
  set κ : (E × Bool) × ℕ → Sym2 (Cycle (E × Bool)) := fun s => routeClass (l.route s)
  set x : E → K := fun e => u e ^ 2
  have hx : ∀ e, x e ≠ 0 := fun e => pow_ne_zero 2 (hu e)
  obtain ⟨F, hF⟩ := exists_eq_of_forall_eq l.strands κ
    (fun s => Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route s) ^ l.mult s))
    fun a ha b hb h => by
      obtain ⟨h₁, h₂⟩ := mult_trace_eq_of_routeClass_eq l x hx ha hb h
      rw [h₂, h₁]
  have hG : ∀ a ∈ l.strands,
      Matrix.trace (loopMatrix Γ (leftStep u) (rightStep u) (l.route a) ^ l.mult a) =
        (∏ t ∈ l.strands with κ t = κ a, weight u t) * F (κ a) := fun a ha => by
    rw [← hF a ha, prod_filter_routeClass l (weight u) (fun s hs t ht h => by
      rw [weight, weight, fst_eq_of_route_eq l hs ht h]) ha, orbitProd_weight_mul l u ha,
      loopMatrix_eq_smul u hu, smul_pow, Matrix.trace_smul, smul_eq_mul]
  rw [ATropicalPoint.value, prod_image_pair l.strands κ _ F hF,
    prod_image_pair l.strands κ _ (fun b => (∏ t ∈ l.strands with κ t = b, weight u t) * F b) hG,
    Finset.prod_mul_distrib, Finset.prod_fiberwise_of_maps_to
      (fun t ht => Finset.mem_image_of_mem κ ht), prod_strands_weight, ← mul_assoc,
    ← prod_sq_zpow_coord l u hu w hw]

omit [Fintype E] in
/-- Along a path that always turns left the first basis vector is multiplied by the square roots
at the oriented edges, the last one left out. -/
theorem pathMatrix_iterate_mulVec (u : E → K) (n : ℕ) (d : E × Bool) :
    (pathMatrix Γ (leftStep u) (rightStep u) (List.iterate Γ.left d (n + 1))).mulVec ![1, 0] =
      (∏ i ∈ Finset.range n, u (Γ.left^[i] d).1) • ![1, 0] := by
  induction n generalizing d with
  | zero => simp [pathMatrix]
  | succ n ih =>
    have h : (leftStep u d).mulVec ![1, 0] = u d.1 • ![1, 0] := by
      ext i
      fin_cases i <;> simp [leftStep, Matrix.mulVec, dotProduct]
    rw [List.iterate, List.iterate, pathMatrix, if_pos rfl, ← Matrix.mulVec_mulVec]
    have := ih (Γ.left d)
    rw [List.iterate] at this
    rw [this, Matrix.mulVec_smul, h, smul_smul, Finset.prod_range_succ']
    rfl

/-- The oriented edges with a given hole on the left are met by turning left, once around it. -/
theorem prod_hole_eq (u : E → K) (d : E × Bool) :
    ∏ d' with Γ.hole d' = Γ.hole d, u d'.1 =
      ∏ i ∈ Finset.range (Function.minimalPeriod Γ.left d), u (Γ.left^[i] d).1 := by
  symm
  refine Finset.prod_nbij (fun i => Γ.left^[i] d) (fun i _ => ?_) ?_ (fun d' hd' => ?_)
    fun i _ => rfl
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Quotient.sound ?_⟩
    exact Equiv.Perm.SameCycle.symm ⟨i, by rw [zpow_natCast, Equiv.Perm.iterate_eq_pow]⟩
  · rw [Finset.coe_range]
    exact Function.iterate_injOn_Iio_minimalPeriod
  · have h : Γ.left.SameCycle d' d := Quotient.exact (Finset.mem_filter.1 hd').2
    obtain ⟨i, hi⟩ := h.symm.exists_nat_pow_eq
    have hd : 0 < Function.minimalPeriod Γ.left d :=
      Function.minimalPeriod_pos_of_mem_periodicPts
        (Γ.left.injective.mem_periodicPts d)
    refine ⟨i % Function.minimalPeriod Γ.left d, ?_, ?_⟩
    · exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ hd))
    · simp only [Function.iterate_mod_minimalPeriod_eq]
      rw [Equiv.Perm.iterate_eq_pow, hi]

/-- **The monodromy around a hole.**  Along the closed path that starts at `d` and always turns
left, once around the hole on the left of `d`, the monodromy in `SL₂` keeps the line of the first
basis vector, the framing line at the hole; its eigenvalue there is the product of the square roots
at the oriented edges around the hole, the factor of this hole in `value_sq`. -/
theorem loopMatrix_face_mulVec (u : E → K) (d : E × Bool) :
    (loopMatrix Γ (leftStep u) (rightStep u)
        (List.iterate Γ.left d (Function.minimalPeriod Γ.left d))).mulVec ![1, 0] =
      (∏ d' with Γ.hole d' = Γ.hole d, u d'.1) • ![1, 0] := by
  have hd : 0 < Function.minimalPeriod Γ.left d :=
    Function.minimalPeriod_pos_of_mem_periodicPts (Γ.left.injective.mem_periodicPts d)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have h : List.iterate Γ.left d (n + 1) ++ (List.iterate Γ.left d (n + 1)).take 1 =
      List.iterate Γ.left d (n + 1 + 1) := by
    have h₁ : Γ.left^[n + 1] d = d := by
      rw [← Nat.succ_eq_add_one, ← hn, Function.iterate_minimalPeriod]
    rw [List.iterate_add _ _ (n + 1) 1, h₁]
    rfl
  rw [prod_hole_eq, hn, Nat.succ_eq_add_one, loopMatrix, h, pathMatrix_iterate_mulVec]

end Checks.SquareRoots
