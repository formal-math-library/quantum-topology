import Canon.Lemmas.AlgebraicTopology.SteenrodSquare
import Canon.Lemmas.RelativeCohomology.Cylinder
import Canon.Lemmas.RelativeCohomology.TripleExact

/-!
# The suspension of a pair by a cube

Let `V` be an open subset of a space `X`, and let `E` be the set of the points `(x, s)` of the
product of `X` and a cube `[0, 1]^k` with `x ∈ V` or with a coordinate of `s` outside `[1/3, 2/3]`.
The cohomology modulo 2 of `(X, V)` in degree `n` is isomorphic to that of `(X × [0, 1]^k, E)` in
degree `n + k`.  The isomorphisms are natural and commute with the Steenrod squares.
-/

universe u

open AlgebraicTopology unitInterval

noncomputable section

namespace ComplementaryLemmas.EtaEssential

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {V : Set X} {W : Set Y}

/-- The isomorphism from the cohomology of `(X, V)` to that of the cylinder of `X` modulo its
ends. -/
def cylinderEquiv (hV : IsOpen V) (n : ℕ) : relativeCohomology (ZMod 2) X (ZMod 2) V n ≃ₗ[ZMod 2]
    relativeCohomology (ZMod 2) (X × I) (ZMod 2) (cylinderEnds V) (n + 1) :=
  (LinearEquiv.ofBijective _ (relativeCohomology.bijective_map_cylinderTop _ _ hV n)).symm.trans
    (LinearEquiv.ofBijective _ (relativeCohomology.bijective_connecting_cylinder _ _ V n))

/-- The isomorphism in terms of the connecting homomorphism. -/
theorem cylinderEquiv_map_cylinderTop (hV : IsOpen V) (n : ℕ)
    (c : relativeCohomology (ZMod 2) (cylinderEnds V) (ZMod 2) (Subtype.val ⁻¹' cylinderLower V)
      n) :
    cylinderEquiv hV n (relativeCohomology.map (ZMod 2) (ZMod 2) n (cylinderTop V)
      (mapsTo_cylinderTop V) c) = relativeCohomology.connecting (ZMod 2) (ZMod 2) (cylinderEnds V)
        (Subtype.val ⁻¹' cylinderLower V) n c := by
  rw [cylinderEquiv, LinearEquiv.trans_apply, LinearEquiv.ofBijective_symm_apply_apply,
    LinearEquiv.ofBijective_apply]

/-- A map of pairs gives a map of the cylinders modulo their ends. -/
theorem mapsTo_cylinderEnds {f : C(X, Y)} (hf : Set.MapsTo f V W) :
    Set.MapsTo (f.prodMap (.id I)) (cylinderEnds V) (cylinderEnds W) :=
  fun _ hp => hp.imp_left fun h => hf h

/-- The isomorphism is natural. -/
theorem map_cylinderEquiv (hV : IsOpen V) (hW : IsOpen W) {f : C(X, Y)} (hf : Set.MapsTo f V W)
    (n : ℕ) (z : relativeCohomology (ZMod 2) Y (ZMod 2) W n) :
    relativeCohomology.map (ZMod 2) (ZMod 2) (n + 1) (f.prodMap (.id I)) (mapsTo_cylinderEnds hf)
      (cylinderEquiv hW n z) =
        cylinderEquiv hV n (relativeCohomology.map (ZMod 2) (ZMod 2) n f hf z) := by
  obtain ⟨c, rfl⟩ := (relativeCohomology.bijective_map_cylinderTop (ZMod 2) (ZMod 2) hW n).2 z
  let f' : C(cylinderEnds V, cylinderEnds W) :=
    ⟨(mapsTo_cylinderEnds hf).restrict, (f.prodMap (.id I)).continuous.restrict _⟩
  have h1 : Set.MapsTo f' (Subtype.val ⁻¹' cylinderLower V) (Subtype.val ⁻¹' cylinderLower W) :=
    fun _ hp => hp.imp_left fun h => hf h
  have h2 : Set.MapsTo (f'.comp (cylinderTop V)) V (Subtype.val ⁻¹' cylinderLower W) :=
    h1.comp (mapsTo_cylinderTop V)
  have h3 : Set.MapsTo ((cylinderTop W).comp f) V (Subtype.val ⁻¹' cylinderLower W) :=
    (mapsTo_cylinderTop W).comp hf
  rw [cylinderEquiv_map_cylinderTop, relativeCohomology.map_connecting _ _ _ _ f' (fun _ => rfl) h1,
    relativeCohomology.map_map _ _ _ _ _ _ _ _ h3, ← cylinderEquiv_map_cylinderTop hV,
    relativeCohomology.map_map _ _ _ _ _ _ _ _ h2]
  rfl

/-- The isomorphism commutes with the Steenrod squares. -/
theorem steenrodSq_cylinderEquiv (hV : IsOpen V) {i n m : ℕ} (h : n + i = m)
    (h' : n + 1 + i = m + 1) (z : relativeCohomology (ZMod 2) X (ZMod 2) V n) :
    steenrodSq i (cylinderEnds V) h' (cylinderEquiv hV n z) =
      cylinderEquiv hV m (steenrodSq i V h z) := by
  obtain ⟨c, rfl⟩ := (relativeCohomology.bijective_map_cylinderTop (ZMod 2) (ZMod 2) hV n).2 z
  rw [cylinderEquiv_map_cylinderTop, steenrodSq_connecting i _ _ h h', ← map_steenrodSq,
    cylinderEquiv_map_cylinderTop]

/-- A homeomorphism of pairs induces an isomorphism of cohomology. -/
def pairEquiv (e : X ≃ₜ Y) (h : e ⁻¹' W = V) (n : ℕ) :
    relativeCohomology (ZMod 2) Y (ZMod 2) W n ≃ₗ[ZMod 2]
      relativeCohomology (ZMod 2) X (ZMod 2) V n :=
  LinearEquiv.ofBijective (relativeCohomology.map (ZMod 2) (ZMod 2) n (e : C(X, Y)) h.ge)
    (relativeCohomology.bijective_map_of_inverse _ _ n (e : C(X, Y)) (e.symm : C(Y, X)) h.ge
      (fun y hy => h.le (show e (e.symm y) ∈ W from (e.apply_symm_apply y).symm ▸ hy))
      (ContinuousMap.ext e.symm_apply_apply)
      (ContinuousMap.ext e.apply_symm_apply))

/-- The isomorphisms of two homeomorphisms of pairs that form a commutative square with maps of
pairs are compatible with these maps. -/
theorem map_pairEquiv {X' Y' : Type u} [TopologicalSpace X'] [TopologicalSpace Y'] {V' : Set X'}
    {W' : Set Y'} (e : X ≃ₜ X') (h : e ⁻¹' V' = V) (e' : Y ≃ₜ Y') (h' : e' ⁻¹' W' = W) {f : C(X, Y)}
    (hf : Set.MapsTo f V W) {f' : C(X', Y')} (hf' : Set.MapsTo f' V' W')
    (hc : ∀ x, e' (f x) = f' (e x)) (n : ℕ) (z : relativeCohomology (ZMod 2) Y' (ZMod 2) W' n) :
    relativeCohomology.map (ZMod 2) (ZMod 2) n f hf (pairEquiv e' h' n z) =
      pairEquiv e h n (relativeCohomology.map (ZMod 2) (ZMod 2) n f' hf' z) := by
  have h1 : Set.MapsTo ((e' : C(Y, Y')).comp f) V W' := fun _ hx => h'.ge (hf hx)
  have h2 : Set.MapsTo (f'.comp (e : C(X, X'))) V W' := fun _ hx => hf' (h.ge hx)
  refine (relativeCohomology.map_map _ _ _ _ _ _ _ _ h1).trans
    (Eq.trans ?_ (relativeCohomology.map_map _ _ _ _ _ _ _ _ h2).symm)
  exact DFunLike.congr_fun (relativeCohomology.map_congr _ _ n h1 h2 (ContinuousMap.ext hc)) z

/-- The points `(x, s)` of the product of `X` and a cube with `x ∈ V` or with a coordinate of `s`
outside `[1/3, 2/3]`. -/
def boxEnds (V : Set X) (k : ℕ) : Set (X × (Fin k → I)) :=
  {p | p.1 ∈ V ∨ ∃ i, (p.2 i : ℝ) < 1 / 3 ∨ 2 / 3 < (p.2 i : ℝ)}

/-- This set is open. -/
theorem isOpen_boxEnds (hV : IsOpen V) (k : ℕ) : IsOpen (boxEnds V k) := by
  simp only [boxEnds, Set.ofPred_or, Set.ofPred_exists]
  exact (hV.preimage continuous_fst).union (isOpen_iUnion fun i =>
    (isOpen_lt (by fun_prop) (by fun_prop)).union (isOpen_lt (by fun_prop) (by fun_prop)))

variable (X) in
/-- The last coordinate of a cube is split off. -/
def boxSplit (k : ℕ) : X × (Fin (k + 1) → I) ≃ₜ (X × (Fin k → I)) × I where
  toFun p := ((p.1, fun i => p.2 i.castSucc), p.2 (Fin.last k))
  invFun q := (q.1.1, Fin.snoc q.1.2 q.2)
  left_inv p := Prod.ext rfl (Fin.snoc_init_self p.2)
  right_inv q := Prod.ext (Prod.ext rfl (Fin.init_snoc (α := fun _ => I) q.2 q.1.2))
    (Fin.snoc_last (α := fun _ => I) q.2 q.1.2)
  continuous_toFun := by fun_prop
  continuous_invFun := (continuous_fst.comp continuous_fst).prodMk
    (Continuous.finSnoc (A := fun _ => I) (continuous_snd.comp continuous_fst) continuous_snd)

/-- The cylinder of a box modulo its ends is a box of one dimension more. -/
theorem preimage_boxSplit (V : Set X) (k : ℕ) :
    boxSplit X k ⁻¹' cylinderEnds (boxEnds V k) = boxEnds V (k + 1) := by
  ext p
  simp only [Set.mem_preimage, cylinderEnds, boxEnds, Set.mem_ofPred_eq, Fin.exists_fin_succ',
    or_assoc]
  rfl

/-- **The suspension isomorphism.**  The cohomology of `(X, V)` in degree `n` is that of the product
with a cube of dimension `k`, modulo the set `boxEnds V k`, in degree `n + k`. -/
def boxEquiv (hV : IsOpen V) (n : ℕ) : (k : ℕ) →
    (relativeCohomology (ZMod 2) X (ZMod 2) V n ≃ₗ[ZMod 2]
      relativeCohomology (ZMod 2) (X × (Fin k → I)) (ZMod 2) (boxEnds V k) (n + k))
  | 0 => pairEquiv (Homeomorph.prodUnique X (Fin 0 → I)) (by ext; simp [boxEnds]) n
  | k + 1 => (boxEquiv hV n k).trans ((cylinderEquiv (isOpen_boxEnds hV k) (n + k)).trans
      (pairEquiv (boxSplit X k) (preimage_boxSplit V k) (n + k + 1)))

/-- The last step of the construction. -/
theorem boxEquiv_succ (hV : IsOpen V) (n k : ℕ) (z : relativeCohomology (ZMod 2) X (ZMod 2) V n) :
    boxEquiv hV n (k + 1) z = pairEquiv (boxSplit X k) (preimage_boxSplit V k) (n + k + 1)
      (cylinderEquiv (isOpen_boxEnds hV k) (n + k) (boxEquiv hV n k z)) := rfl

/-- A map of pairs gives a map of the boxes. -/
theorem mapsTo_boxEnds {f : C(X, Y)} (hf : Set.MapsTo f V W) (k : ℕ) :
    Set.MapsTo (f.prodMap (.id (Fin k → I))) (boxEnds V k) (boxEnds W k) :=
  fun _ hp => hp.imp_left fun h => hf h

/-- The suspension isomorphism is natural. -/
theorem map_boxEquiv (hV : IsOpen V) (hW : IsOpen W) {f : C(X, Y)} (hf : Set.MapsTo f V W) (n : ℕ)
    (z : relativeCohomology (ZMod 2) Y (ZMod 2) W n) (k : ℕ) :
    relativeCohomology.map (ZMod 2) (ZMod 2) (n + k) (f.prodMap (.id (Fin k → I)))
      (mapsTo_boxEnds hf k) (boxEquiv hW n k z) =
        boxEquiv hV n k (relativeCohomology.map (ZMod 2) (ZMod 2) n f hf z) := by
  induction k with
  | zero => exact map_pairEquiv _ _ _ _ (mapsTo_boxEnds hf 0) hf (fun _ => rfl) n z
  | succ k ih =>
    rw [boxEquiv_succ, boxEquiv_succ, ← ih, ← map_cylinderEquiv (isOpen_boxEnds hV k)]
    exact map_pairEquiv _ _ _ _ (mapsTo_boxEnds hf (k + 1)) (mapsTo_cylinderEnds
      (mapsTo_boxEnds hf k)) (fun _ => rfl) (n + k + 1) _

/-- The suspension isomorphism commutes with the Steenrod squares. -/
theorem steenrodSq_boxEquiv (hV : IsOpen V) {i n m : ℕ} (h : n + i = m)
    (z : relativeCohomology (ZMod 2) X (ZMod 2) V n) (k : ℕ) (h' : n + k + i = m + k) :
    steenrodSq i (boxEnds V k) h' (boxEquiv hV n k z) = boxEquiv hV m k (steenrodSq i V h z) := by
  induction k with
  | zero => exact (map_steenrodSq i h _ _ z).symm
  | succ k ih =>
    rw [boxEquiv_succ, boxEquiv_succ, ← ih (by omega),
      ← steenrodSq_cylinderEquiv _ (by omega) (by omega)]
    exact (map_steenrodSq i h' _ _ _).symm

end ComplementaryLemmas.EtaEssential
