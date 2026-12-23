import Canon.CombinatorialMap.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Words along edge paths of a combinatorial map

Tools for computing with products of group elements along edge paths and along the boundaries of
faces of a combinatorial map. They do not mention the edge-path group itself, so they apply to any
set of relators.

## Main results

* `CombinatorialMapB.IsPath.prod_map_eq_of_potential`: if the value of each dart is the difference
  of a potential at its two ends, the product along a path is the difference at the end points.
* `CombinatorialMapB.prod_map_range_iterate_eq_one`: a function on the darts whose product once
  around each orbit is trivial has trivial product along any number of steps that returns to the
  start.
* `CombinatorialMapB.prod_map_range_pow_eq_one_of_checks`: the same for a permutation, from
  finitely many checks.
* `CombinatorialMapB.prod_map_eq_one_of_mem_normalClosure`: a map that kills the relators kills
  every word of their normal closure.
* `CombinatorialMapB.IsFlat`: a function from the darts to a group that inverts under `flip` and
  has trivial product around every face (a flat connection on the surface).
* `CombinatorialMapB.isFlat_of_checks`: flatness from finitely many checks.
* `CombinatorialMapB.mem_normalClosure_of_forall_flat`: a word that every flat function kills lies
  in the normal closure of any set of relators that makes the classes of the darts flat.
* `CombinatorialMapB.connected_of_parent`: the rotation and the flip act transitively on the darts
  when every dart but one has a parent of smaller rank.
* `CombinatorialMapB.ofTables`: a combinatorial map from tables whose laws can be checked by
  computation.
* `CombinatorialMapB.card_darts_at_vert`, `CombinatorialMapB.card_darts_of_edge`: the number of
  darts at a vertex is the period of a dart under `rot`; an edge has two darts.
-/

namespace CombinatorialMapB

section Path

variable {D V E F : Type*} [Finite D]

/-- If every dart `d` of a path `γ` from `u` to `w` has value `c d = (g x)⁻¹ * g y`, where `x`
and `y` are the vertices at the start and the end of `d`, then the product of the values along
`γ` is `(g u)⁻¹ * g w`. -/
theorem IsPath.prod_map_eq_of_potential {G : Type*} [Group G] {M : CombinatorialMapB D V E F}
    {c : D → G} {g : V → G} :
    ∀ {γ : List D} {u w : V}, M.IsPath γ u w →
      (∀ d ∈ γ, c d = (g (M.vert d))⁻¹ * g (M.vert (M.flip d))) →
      (γ.map c).prod = (g u)⁻¹ * g w
  | [], u, w, h, _ => by
    have huw : u = w := h
    simp [huw]
  | d :: γ, u, w, h, hc => by
    obtain ⟨hd, hγ⟩ := h
    have ih := IsPath.prod_map_eq_of_potential hγ fun d' hd' => hc d' (List.mem_cons_of_mem _ hd')
    rw [List.map_cons, List.prod_cons, ih, hc d List.mem_cons_self, hd, mul_assoc,
      mul_inv_cancel_left]

end Path

section Orbit

variable {D : Type*}

/-- The product of a function along `m * q` steps of an orbit that closes up after `m` steps is
the `q`-th power of the product along `m` steps. -/
theorem prod_map_range_iterate_mul {G : Type*} [Monoid G] (φ : D → D) (c : D → G) (d : D)
    (m q : ℕ) (hm : φ^[m] d = d) :
    ((List.range (m * q)).map fun k => c (φ^[k] d)).prod =
      ((List.range m).map fun k => c (φ^[k] d)).prod ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hq : φ^[m * q] d = d := by
      clear ih
      induction q with
      | zero => simp
      | succ q ihq => rw [Nat.mul_succ, Function.iterate_add_apply, hm, ihq]
    rw [Nat.mul_succ, List.range_add, List.map_append, List.prod_append, ih, pow_succ,
      List.map_map]
    congr 2
    refine List.map_congr_left fun k _ => ?_
    rw [Function.comp_apply, Nat.add_comm, Function.iterate_add_apply, hq]

/-- If `m` is the least positive number of steps after which the orbit of `d` closes up, and the
product of `c` along these `m` steps is trivial, then the product of `c` along any number `n` of
steps after which the orbit closes up is trivial. -/
theorem prod_map_range_iterate_eq_one {G : Type*} [Monoid G] (φ : D → D) (c : D → G) (d : D)
    (m : ℕ) (hm0 : 0 < m) (hm : φ^[m] d = d) (hmin : ∀ j < m, 0 < j → φ^[j] d ≠ d)
    (hc : ((List.range m).map fun k => c (φ^[k] d)).prod = 1) (n : ℕ) (hn : φ^[n] d = d) :
    ((List.range n).map fun k => c (φ^[k] d)).prod = 1 := by
  have hmod : φ^[n % m] d = d :=
    Function.IsPeriodicPt.mod (f := φ) (x := d) (m := n) (n := m) hn hm
  have hr : n % m = 0 := by
    by_contra h0
    exact hmin _ (Nat.mod_lt _ hm0) (Nat.pos_of_ne_zero h0) hmod
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hr
  rw [prod_map_range_iterate_mul φ c d m q hm, hc, one_pow]

/-- For a permutation `ψ`, a function `c` whose product once around the cycle of each point is
trivial has trivial product along any number of steps that returns to the start. The cycle of a
point is given by the least positive number `m < N` of steps after which it returns. -/
theorem prod_map_range_pow_eq_one_of_checks {G : Type*} [Monoid G] (ψ : Equiv.Perm D) (c : D → G)
    (N : ℕ)
    (h : ∀ d, ∃ m < N, 0 < m ∧ ψ^[m] d = d ∧ (∀ j < m, 0 < j → ψ^[j] d ≠ d) ∧
      ((List.range m).map fun k => c (ψ^[k] d)).prod = 1)
    (d : D) (n : ℕ) (hn : (ψ ^ n) d = d) :
    ((List.range n).map fun k => c ((ψ ^ k) d)).prod = 1 := by
  obtain ⟨m, -, hm0, hm, hmin, hprod⟩ := h d
  exact prod_map_range_iterate_eq_one ψ c d m hm0 hm hmin hprod n hn

end Orbit

section Relators

variable {D : Type*}

/-- A map from the generators to a group that kills every relator kills every word in the normal
closure of the relators. -/
theorem prod_map_eq_one_of_mem_normalClosure {H : Type*} [Group H] {R : Set (FreeGroup D)}
    {f : D → H} (hR : ∀ w ∈ R, FreeGroup.lift f w = 1) {γ : List D}
    (hγ : (γ.map FreeGroup.of).prod ∈ Subgroup.normalClosure R) : (γ.map f).prod = 1 := by
  have hle : Subgroup.normalClosure R ≤ (FreeGroup.lift f).ker :=
    Subgroup.normalClosure_le_normal fun w hw => MonoidHom.mem_ker.mpr (hR w hw)
  have h := MonoidHom.mem_ker.mp (hle hγ)
  rwa [map_list_prod, List.map_map, show (FreeGroup.lift f) ∘ FreeGroup.of = f from
    funext fun x => FreeGroup.lift_apply_of] at h

end Relators

section Flat

variable {D V E F : Type*} [Finite D]

/-- A function `c` from the darts of a combinatorial map to a group is flat when the two darts of
an edge have inverse values and the product of the values along the boundary of every face is
trivial: for every dart `d` and every `n` with `(rot⁻¹ * flip) ^ n` fixing `d`, the product of
`c` over `d, φ d, …, φ ^ (n - 1) d` is `1`, where `φ = rot⁻¹ * flip`. -/
def IsFlat {G : Type*} [Group G] (M : CombinatorialMapB D V E F) (c : D → G) : Prop :=
  (∀ d, c (M.flip d) = (c d)⁻¹) ∧
    ∀ d n, ((M.rot⁻¹ * M.flip) ^ n) d = d →
      ((List.range n).map fun k => c (((M.rot⁻¹ * M.flip) ^ k) d)).prod = 1

variable {G : Type*} [Group G] {M : CombinatorialMapB D V E F} {c : D → G}

/-- A flat function kills the word of an edge run there and back. -/
theorem IsFlat.lift_of_mul_of_flip (hc : M.IsFlat c) (d : D) :
    FreeGroup.lift c (FreeGroup.of d * FreeGroup.of (M.flip d)) = 1 := by
  rw [map_mul, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, hc.1, mul_inv_cancel]

/-- A flat function kills the word of a walk along the boundary of a face that returns to its
first dart. -/
theorem IsFlat.lift_faceWord (hc : M.IsFlat c) (d : D) (n : ℕ)
    (h : ((M.rot⁻¹ * M.flip) ^ n) d = d) :
    FreeGroup.lift c
      ((List.range n).map fun k => FreeGroup.of (((M.rot⁻¹ * M.flip) ^ k) d)).prod = 1 := by
  rw [map_list_prod, List.map_map]
  have hfun : (FreeGroup.lift c ∘ fun k => FreeGroup.of (((M.rot⁻¹ * M.flip) ^ k) d)) =
      fun k => c (((M.rot⁻¹ * M.flip) ^ k) d) := funext fun k => FreeGroup.lift_apply_of
  rw [hfun]
  exact hc.2 d n h

/-- The steps of the boundary walk of a face, written with iterates of a function. -/
theorem faceStep_pow_apply (M : CombinatorialMapB D V E F) (k : ℕ) (d : D) :
    ((M.rot⁻¹ * M.flip) ^ k) d = (fun x => M.rot.symm (M.flip x))^[k] d := by
  rw [← Equiv.Perm.iterate_eq_pow]
  rfl

/-- The product of a flat function along a listed boundary walk of a face is trivial: `l` lists
the `n` darts met from `d` on, and the walk returns to `d` after `n` steps. -/
theorem IsFlat.prod_cycle (hc : M.IsFlat c) (d : D) (n : ℕ) (l : List D)
    (hl : ((List.range n).map fun k => (fun x => M.rot.symm (M.flip x))^[k] d) = l)
    (hd : (fun x => M.rot.symm (M.flip x))^[n] d = d) : (l.map c).prod = 1 := by
  have h := hc.2 d n (by rw [faceStep_pow_apply]; exact hd)
  rw [← hl, List.map_map]
  have hfun : (c ∘ fun k => (fun x => M.rot.symm (M.flip x))^[k] d) =
      fun k => c (((M.rot⁻¹ * M.flip) ^ k) d) :=
    funext fun k => by rw [Function.comp_apply, faceStep_pow_apply]
  rw [hfun]
  exact h

/-- Flatness from finitely many checks: the two darts of each edge have inverse values, and for
each dart the product along the boundary walk of its face, run once, is trivial. The number `m` of
steps of that walk is the least positive one after which it returns to the dart. -/
theorem isFlat_of_checks (M : CombinatorialMapB D V E F) (c : D → G) (N : ℕ)
    (h1 : ∀ d, c (M.flip d) = (c d)⁻¹)
    (h2 : ∀ d, ∃ m < N, 0 < m ∧ (fun x => M.rot.symm (M.flip x))^[m] d = d ∧
      (∀ j < m, 0 < j → (fun x => M.rot.symm (M.flip x))^[j] d ≠ d) ∧
      ((List.range m).map fun k => c ((fun x => M.rot.symm (M.flip x))^[k] d)).prod = 1) :
    M.IsFlat c := by
  refine ⟨h1, fun d n hn => ?_⟩
  obtain ⟨m, -, hm0, hm, hmin, hprod⟩ := h2 d
  have h := prod_map_range_iterate_eq_one (fun x => M.rot.symm (M.flip x)) c d m hm0 hm hmin
    hprod n (by rw [← faceStep_pow_apply]; exact hn)
  have hfun : (fun k => c (((M.rot⁻¹ * M.flip) ^ k) d)) =
      fun k => c ((fun x => M.rot.symm (M.flip x))^[k] d) :=
    funext fun k => by rw [faceStep_pow_apply]
  rw [hfun]
  exact h

/-- The classes of the darts in the quotient of the free group on the darts by a normal subgroup
form a flat function as soon as the subgroup contains the word of every edge run there and back
and the word of every closed boundary walk of a face. -/
theorem isFlat_mk_of (M : CombinatorialMapB D V E F) (N : Subgroup (FreeGroup D)) [N.Normal]
    (h1 : ∀ d, FreeGroup.of d * FreeGroup.of (M.flip d) ∈ N)
    (h2 : ∀ d n, ((M.rot⁻¹ * M.flip) ^ n) d = d →
      ((List.range n).map fun k => FreeGroup.of (((M.rot⁻¹ * M.flip) ^ k) d)).prod ∈ N) :
    M.IsFlat fun d => (QuotientGroup.mk (FreeGroup.of d) : FreeGroup D ⧸ N) := by
  refine ⟨fun d => ?_, fun d n hn => ?_⟩
  · refine eq_inv_of_mul_eq_one_right ?_
    rw [← QuotientGroup.mk_mul]
    exact (QuotientGroup.eq_one_iff _).mpr (h1 d)
  · have h := (QuotientGroup.eq_one_iff _).mpr (h2 d n hn)
    rw [← h, ← QuotientGroup.mk'_apply, map_list_prod, List.map_map]
    rfl

/-- A word in the darts lies in the normal closure of a set of relators as soon as that closure
contains the word of every edge run there and back and of every closed boundary walk of a face,
and every flat function with values in the quotient group has trivial product along the word. -/
theorem mem_normalClosure_of_forall_flat (M : CombinatorialMapB D V E F) (R : Set (FreeGroup D))
    (h1 : ∀ d, FreeGroup.of d * FreeGroup.of (M.flip d) ∈ Subgroup.normalClosure R)
    (h2 : ∀ d n, ((M.rot⁻¹ * M.flip) ^ n) d = d →
      ((List.range n).map fun k => FreeGroup.of (((M.rot⁻¹ * M.flip) ^ k) d)).prod ∈
        Subgroup.normalClosure R)
    (γ : List D)
    (h : ∀ c : D → FreeGroup D ⧸ Subgroup.normalClosure R, M.IsFlat c → (γ.map c).prod = 1) :
    (γ.map FreeGroup.of).prod ∈ Subgroup.normalClosure R := by
  have h3 := h _ (isFlat_mk_of M (Subgroup.normalClosure R) h1 h2)
  refine (QuotientGroup.eq_one_iff _).mp ?_
  rw [← h3, ← QuotientGroup.mk'_apply, map_list_prod, List.map_map]
  rfl

end Flat

section Connected

variable {D V E F : Type*} [Finite D]

/-- The rotation and the flip of a combinatorial map act transitively on the darts as soon as
every dart other than a root `d₀` is the image under `rot` or `flip` of a parent of smaller
rank. -/
theorem connected_of_parent (M : CombinatorialMapB D V E F) (d₀ : D) (par : D → D) (rk : D → ℕ)
    (h : ∀ d, d = d₀ ∨ ((d = M.rot (par d) ∨ d = M.flip (par d)) ∧ rk (par d) < rk d)) :
    ∀ d d' : D, ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d = d' := by
  have hroot : ∀ (n : ℕ) (d : D), rk d ≤ n →
      ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d₀ = d := by
    intro n
    induction n with
    | zero =>
      intro d hd
      rcases h d with rfl | ⟨-, hlt⟩
      · exact ⟨1, one_mem _, rfl⟩
      · omega
    | succ n ih =>
      intro d hd
      rcases h d with rfl | ⟨hpar, hlt⟩
      · exact ⟨1, one_mem _, rfl⟩
      · obtain ⟨s, hs, hsd⟩ := ih (par d) (by omega)
        rcases hpar with hr | hf
        · exact ⟨M.rot * s, mul_mem (Subgroup.subset_closure (by simp)) hs, by
            rw [Equiv.Perm.mul_apply, hsd, ← hr]⟩
        · exact ⟨M.flip * s, mul_mem (Subgroup.subset_closure (by simp)) hs, by
            rw [Equiv.Perm.mul_apply, hsd, ← hf]⟩
  intro d d'
  obtain ⟨s, hs, hsd⟩ := hroot (rk d) d le_rfl
  obtain ⟨s', hs', hsd'⟩ := hroot (rk d') d' le_rfl
  refine ⟨s' * s⁻¹, mul_mem hs' (inv_mem hs), ?_⟩
  rw [Equiv.Perm.mul_apply, ← hsd, Equiv.Perm.inv_def, Equiv.symm_apply_apply, hsd']

end Connected

section Cells

variable {D V E F : Type*} [Finite D]

/-- Turning a dart around its vertex does not change the vertex. -/
theorem vert_rot_eq (M : CombinatorialMapB D V E F) (d : D) : M.vert (M.rot d) = M.vert d :=
  ((M.vert_eq_iff d (M.rot d)).2 ⟨1, by simp⟩).symm

/-- The two ends of an edge have the same edge. -/
theorem edge_flip_eq (M : CombinatorialMapB D V E F) (d : D) : M.edge (M.flip d) = M.edge d :=
  ((M.edge_eq_iff d (M.flip d)).2 (Or.inr rfl)).symm

/-- The face to the left of the other end of the edge of a dart is the face to the left of the
previous dart at the vertex. -/
theorem face_flip_eq (M : CombinatorialMapB D V E F) (d : D) :
    M.face (M.flip d) = M.face (M.rot.symm d) :=
  (M.face_eq_iff (M.flip d) (M.rot.symm d)).2 ⟨1, by simp [M.flip_flip]⟩

/-- Turning a dart any number of times around its vertex does not change the vertex. -/
theorem vert_iterate_rot (M : CombinatorialMapB D V E F) (d : D) (k : ℕ) :
    M.vert (M.rot^[k] d) = M.vert d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', vert_rot_eq, ih]

/-- The number of darts at the vertex of a dart is the least period of the dart under `rot`. -/
theorem card_darts_at_vert (M : CombinatorialMapB D V E F) (d : D) :
    Nat.card {d' // M.vert d' = M.vert d} = Function.minimalPeriod M.rot d := by
  have hp : 0 < Function.minimalPeriod M.rot d :=
    Function.minimalPeriod_pos_of_mem_periodicPts (M.rot.injective.mem_periodicPts d)
  let g : Fin (Function.minimalPeriod M.rot d) → {d' // M.vert d' = M.vert d} :=
    fun k => ⟨M.rot^[k] d, vert_iterate_rot M d k⟩
  have hg : Function.Bijective g := by
    constructor
    · intro i j hij
      exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.2 j.2 (congrArg Subtype.val hij))
    · rintro ⟨d', hd'⟩
      obtain ⟨n, hn⟩ := ((M.vert_eq_iff d d').1 hd'.symm).exists_nat_pow_eq
      refine ⟨⟨n % Function.minimalPeriod M.rot d, Nat.mod_lt _ hp⟩, Subtype.ext ?_⟩
      change M.rot^[n % Function.minimalPeriod M.rot d] d = d'
      rw [Function.iterate_mod_minimalPeriod_eq, ← hn, Equiv.Perm.iterate_eq_pow]
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_fin]

/-- An edge has two darts. -/
theorem card_darts_of_edge (M : CombinatorialMapB D V E F) (e : E) :
    Nat.card {d // M.edge d = e} = 2 := by
  obtain ⟨d, rfl⟩ := M.edge_surjective e
  let g : Bool → {d' // M.edge d' = M.edge d} :=
    fun b => if b then ⟨M.flip d, edge_flip_eq M d⟩ else ⟨d, rfl⟩
  have hg : Function.Bijective g := by
    constructor
    · intro i j hij
      cases i <;> cases j <;> simp [g, M.flip_ne, (M.flip_ne d).symm] at hij ⊢
    · rintro ⟨d', hd'⟩
      rcases (M.edge_eq_iff d d').1 hd'.symm with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The number of darts is the sum, over the cells of one kind, of the numbers of their darts. -/
theorem card_darts_eq_sum {C : Type*} [Fintype C] (f : D → C) :
    Nat.card D = ∑ c, Nat.card {d // f d = c} := by
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]

end Cells

section Tables

variable {D V E F : Type*} [Finite D]

/-- A function on the darts that is unchanged by a permutation is constant on its cycles. -/
theorem apply_eq_of_sameCycle {β : Type*} {f : Equiv.Perm D} {g : D → β}
    (hg : ∀ d, g (f d) = g d) {x y : D} (h : f.SameCycle x y) : g x = g y := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hg]; exact ih

/-- A combinatorial map from a rotation, a flip and three labellings of the darts, under
hypotheses that can be checked by computation when the darts are listed: the labels are unchanged
along the cycles, and two darts with the same label are joined by at most `N` steps. -/
def ofTables (rot flip : Equiv.Perm D) (vert : D → V) (edge : D → E) (face : D → F) (N : ℕ)
    (hff : ∀ d, flip (flip d) = d) (hfn : ∀ d, flip d ≠ d)
    (hv : ∀ v, ∃ d, vert d = v) (he : ∀ e, ∃ d, edge d = e) (hf : ∀ p, ∃ d, face d = p)
    (hvr : ∀ d, vert (rot d) = vert d)
    (hvc : ∀ d d', vert d = vert d' → ∃ k < N, rot^[k] d = d')
    (hee : ∀ d d', edge d = edge d' ↔ d' = d ∨ d' = flip d)
    (hfr : ∀ d, face (rot.symm (flip d)) = face d)
    (hfc : ∀ d d', face d = face d' → ∃ k < N, (fun x => rot.symm (flip x))^[k] d = d') :
    CombinatorialMapB D V E F where
  rot := rot
  flip := flip
  vert := vert
  edge := edge
  face := face
  flip_flip := hff
  flip_ne := hfn
  vert_surjective := hv
  edge_surjective := he
  face_surjective := hf
  vert_eq_iff d d' :=
    ⟨fun h => by
      obtain ⟨k, -, hk⟩ := hvc d d' h
      exact ⟨k, by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]; exact hk⟩,
    fun h => apply_eq_of_sameCycle hvr h⟩
  edge_eq_iff := hee
  face_eq_iff d d' :=
    ⟨fun h => by
      obtain ⟨k, -, hk⟩ := hfc d d' h
      exact ⟨k, by rw [zpow_natCast, ← Equiv.Perm.iterate_eq_pow]; exact hk⟩,
    fun h => apply_eq_of_sameCycle (f := rot⁻¹ * flip) hfr h⟩

end Tables

end CombinatorialMapB
