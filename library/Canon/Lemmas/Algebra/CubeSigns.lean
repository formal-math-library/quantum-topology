/-
Normal form of a cube of isomorphisms with anticommuting squares.
-/
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination

/-!
# Cubes of isomorphisms with anticommuting squares

Let a module `H m s` be given for every natural number `m` and every vertex `s` of the cube
`{0, 1}^n`; the modules that matter are those with `m` the number of coordinates `1` of `s`.
Along every edge, from a vertex `s` with the coordinate `c` equal to `0` to the vertex with this
coordinate changed to `1`, let a linear isomorphism from `H m s` to the module of the upper
vertex in the degree `m + 1` be given, such that the two composites around every square are
opposite.  Then all the modules are identified with the module at the vertex `0` in such a way
that every isomorphism of an edge becomes a prescribed sign, for any signs of the edges that
square to one and anticommute around the squares.  Two such identifications commute with every
family of maps that commutes with the isomorphisms of the edges.

This is the bookkeeping of signs in cellular cochain complexes of cubical diagrams: the
isomorphisms of the edges are connecting maps, which raise the degree by one and anticommute
because the cellular differential squares to zero.

## Main definitions

* `CubeSigns.normalFormMap κ sg m s`: the map from the module at the vertex `0` to `H m s`.

## Main results

* `CubeSigns.exists_normalForm`: the identifications exist.
* `CubeSigns.map_normalForm`: they are natural.
-/

open Function

namespace CubeSigns

variable {n : ℕ}

/-- The number of coordinates `1` of a vertex of the cube. -/
def weight (s : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => s i = true).card

/-- Changing a coordinate `0` of a vertex to `1` adds one to the number of its coordinates `1`. -/
theorem weight_update_true {s : Fin n → Bool} {c : Fin n} (hc : s c = false) :
    weight (update s c true) = weight s + 1 := by
  unfold weight
  have h : (Finset.univ.filter fun i => update s c true i = true) =
      insert c (Finset.univ.filter fun i => s i = true) := by
    ext i
    by_cases hi : i = c
    · subst hi
      simp
    · simp [hi]
  rw [h, Finset.card_insert_of_notMem (by simp [hc])]

/-- Changing a coordinate `1` of a vertex to `0` takes one off the number of its coordinates `1`. -/
theorem weight_update_false {s : Fin n → Bool} {c : Fin n} (hc : s c = true) :
    weight (update s c false) + 1 = weight s := by
  have h := weight_update_true (s := update s c false) (c := c) (update_self c false s)
  rw [update_idem, update_eq_self_iff.2 hc.symm] at h
  exact h.symm

/-- A vertex without a coordinate `1` is the vertex `0`. -/
theorem eq_of_weight_eq_zero {s : Fin n → Bool} (h : weight s = 0) : s = fun _ => false := by
  funext i
  by_contra hi
  have hmem : i ∈ Finset.univ.filter fun i => s i = true := by simpa using hi
  exact absurd (Finset.card_pos.2 ⟨i, hmem⟩) (by unfold weight at h; omega)

/-- A vertex with a positive number of coordinates `1` has a coordinate `1`. -/
theorem exists_eq_true_of_weight_pos {s : Fin n → Bool} (h : 0 < weight s) : ∃ c, s c = true := by
  obtain ⟨c, hc⟩ := Finset.card_pos.1 h
  exact ⟨c, by simpa using hc⟩

/-- Changing a coordinate `1` of a vertex to `0` and back to `1` gives the vertex back. -/
theorem update_update_false_true {t : Fin n → Bool} {c : Fin n} (hc : t c = true) :
    update (update t c false) c true = t := by
  rw [update_idem]
  exact update_eq_self_iff.2 hc.symm

variable {R : Type*} [Ring R] {H : ℕ → (Fin n → Bool) → Type*} [∀ m s, AddCommGroup (H m s)]
  [∀ m s, Module R (H m s)] (κ : ∀ m s t, H m s →ₗ[R] H (m + 1) t)
  (sg : (Fin n → Bool) → Fin n → ℤ)

/-- The map from the module at the vertex `0` to the module `H m s` of a cube of modules with
maps `κ` along the edges and signs `sg` of the edges: the identity at the vertex `0` in the
degree `0`, and in the degree `m + 1` at a vertex `t` with a coordinate `c` equal to `1` the map
of the degree `m` at the vertex `t` with `c` changed to `0`, followed by the map of the edge and
multiplied by its sign.  Only its values at the vertices `s` with `m` coordinates `1` matter;
for these the choice of the coordinate `c` does not matter, if the squares anticommute. -/
noncomputable def normalFormMap :
    ∀ (m : ℕ) (s : Fin n → Bool), H 0 (fun _ => false) →ₗ[R] H m s
  | 0, s => if h : (fun _ => false) = s then h ▸ LinearMap.id else 0
  | m + 1, t =>
    if h : ∃ c, t c = true then
      sg (update t h.choose false) h.choose •
        (κ m (update t h.choose false) t ∘ₗ normalFormMap m (update t h.choose false))
    else 0

/-- In the degree `0` the map at the vertex `0` is the identity. -/
theorem normalFormMap_zero (x : H 0 (fun _ => false)) :
    normalFormMap κ sg 0 (fun _ => false) x = x := by
  rw [normalFormMap, dif_pos rfl]
  rfl

/-- In the degree `m + 1`, at a vertex `t` with a coordinate `1`, the map is, for some coordinate
`c` of `t` equal to `1`, the map of the degree `m` at the vertex `t` with `c` changed to `0`,
followed by the map of the edge and multiplied by its sign. -/
theorem exists_normalFormMap_succ (m : ℕ) {t : Fin n → Bool} (h : ∃ c, t c = true) :
    ∃ c, t c = true ∧ ∀ x, normalFormMap κ sg (m + 1) t x =
      sg (update t c false) c •
        κ m (update t c false) t (normalFormMap κ sg m (update t c false) x) := by
  refine ⟨h.choose, h.choose_spec, fun x => ?_⟩
  rw [normalFormMap, dif_pos h]
  rfl

variable {κ sg}

/-- The maps to the modules of the vertices with `m` coordinates `1` are bijective, if the maps
of the edges are. -/
theorem bijective_normalFormMap
    (hbij : ∀ m s c, weight s = m → s c = false → Bijective (κ m s (update s c true)))
    (h1 : ∀ s c, sg s c * sg s c = 1) :
    ∀ (m : ℕ) (s : Fin n → Bool), weight s = m → Bijective (normalFormMap κ sg m s) := by
  intro m
  induction m with
  | zero =>
    intro s hs
    have hs0 := eq_of_weight_eq_zero hs
    subst hs0
    have h : ⇑(normalFormMap κ sg 0 fun _ : Fin n => false) = id :=
      funext fun x => normalFormMap_zero κ sg x
    rw [h]
    exact bijective_id
  | succ m ih =>
    intro t ht
    obtain ⟨c, hc, hx⟩ := exists_normalFormMap_succ κ sg m
      (exists_eq_true_of_weight_pos (s := t) (by omega))
    have hw : weight (update t c false) = m := by
      have := weight_update_false hc
      omega
    have hb2 : Bijective (κ m (update t c false) t) := by
      have h2 := hbij m (update t c false) c hw (update_self _ _ _)
      rw [update_update_false_true hc] at h2
      exact h2
    have hb3 := hb2.comp (ih _ hw)
    have hfun : ⇑(normalFormMap κ sg (m + 1) t) = fun x => sg (update t c false) c •
        (κ m (update t c false) t ∘ normalFormMap κ sg m (update t c false)) x :=
      funext hx
    rw [hfun]
    refine ⟨fun x y hxy => hb3.1 ?_, fun y => ?_⟩
    · have h3 := congrArg (fun z => sg (update t c false) c • z) hxy
      simp only [smul_smul, h1, one_smul] at h3
      exact h3
    · obtain ⟨x, hx'⟩ := hb3.2 (sg (update t c false) c • y)
      refine ⟨x, ?_⟩
      simp only
      rw [hx', smul_smul, h1, one_smul]

/-- The map of an edge carries the map to its lower vertex to the sign of the edge times the
map to its upper vertex. -/
theorem normalFormMap_edge
    (hsq : ∀ m s c c', weight s = m → c ≠ c' → s c = false → s c' = false →
      κ (m + 1) (update s c true) (update (update s c true) c' true) ∘ₗ
          κ m s (update s c true) =
        -(κ (m + 1) (update s c' true) (update (update s c true) c' true) ∘ₗ
          κ m s (update s c' true)))
    (h1 : ∀ s c, sg s c * sg s c = 1)
    (hanti : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      sg s c * sg (update s c true) c' = -(sg s c' * sg (update s c' true) c)) :
    ∀ (m : ℕ) (s : Fin n → Bool) (c : Fin n), weight s = m → s c = false →
      ∀ x, κ m s (update s c true) (normalFormMap κ sg m s x) =
        sg s c • normalFormMap κ sg (m + 1) (update s c true) x := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s c hs hc x
    obtain ⟨c₀, htc₀, hx⟩ := exists_normalFormMap_succ κ sg m (t := update s c true)
      ⟨c, update_self _ _ _⟩
    rw [hx]
    by_cases hcc : c₀ = c
    · subst hcc
      have hs' : update (update s c₀ true) c₀ false = s := by
        rw [update_idem]
        exact update_eq_self_iff.2 hc.symm
      rw [hs', smul_smul, h1, one_smul]
    · have hsc₀ : s c₀ = true := by rwa [update_of_ne hcc] at htc₀
      have hw := weight_update_false hsc₀
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hwr : weight (update s c₀ false) = m' := by omega
      have hrc₀ : update s c₀ false c₀ = false := update_self _ _ _
      have hrc : update s c₀ false c = false := by
        rw [update_of_ne (Ne.symm hcc)]
        exact hc
      have hrs : update (update s c₀ false) c₀ true = s := update_update_false_true hsc₀
      have hs' : update (update s c true) c₀ false = update (update s c₀ false) c true :=
        update_comm (Ne.symm hcc) true false s
      have e1 := ih m' (Nat.lt_succ_self m') _ c₀ hwr hrc₀ x
      have e2 := ih m' (Nat.lt_succ_self m') _ c hwr hrc x
      have e3 := LinearMap.congr_fun (hsq m' _ c₀ c hwr hcc hrc₀ hrc)
        (normalFormMap κ sg m' (update s c₀ false) x)
      have e4 := hanti _ c₀ c hcc hrc₀ hrc
      rw [hrs] at e1 e3 e4
      rw [hs']
      generalize update s c₀ false = r at e1 e2 e3 e4 ⊢
      have hψs : normalFormMap κ sg (m' + 1) s x =
          sg r c₀ • κ m' r s (normalFormMap κ sg m' r x) := by
        rw [e1, smul_smul, h1, one_smul]
      have e3' : κ (m' + 1) s (update s c true) (κ m' r s (normalFormMap κ sg m' r x)) =
          -(κ (m' + 1) (update r c true) (update s c true)
            (κ m' r (update r c true) (normalFormMap κ sg m' r x))) := e3
      rw [hψs, map_zsmul, e3', e2, map_zsmul, smul_neg, smul_smul, smul_smul, ← neg_smul]
      congr 1
      have ha := h1 r c₀
      have he := h1 (update r c true) c₀
      linear_combination (-(sg r c₀ * sg (update r c true) c₀)) * e4 +
        (sg s c * sg (update r c true) c₀) * ha + (sg r c₀ * sg r c) * he

variable (κ sg)

/-- **Normal form of a cube of isomorphisms with anticommuting squares.**  Let `H m s` be
modules, for natural numbers `m` and vertices `s` of the cube, and `κ m s t : H m s → H (m + 1) t`
linear maps, of which only those along the edges matter: from `s` with `m` coordinates `1` and
the coordinate `c` equal to `0` to `s` with this coordinate changed to `1`.  If the maps of the
edges are bijective and the two composites around every square are opposite, then for all signs
`sg` of the edges that square to one and anticommute around the squares there are isomorphisms
`ψ m s` from the module at the vertex `0` in the degree `0` to the modules `H m s` of the
vertices with `m` coordinates `1`, the identity at the vertex `0`, such that the map of every
edge carries `ψ` at its lower end to the sign of the edge times `ψ` at its upper end. -/
theorem exists_normalForm
    (hbij : ∀ m s c, weight s = m → s c = false → Bijective (κ m s (update s c true)))
    (hsq : ∀ m s c c', weight s = m → c ≠ c' → s c = false → s c' = false →
      κ (m + 1) (update s c true) (update (update s c true) c' true) ∘ₗ
          κ m s (update s c true) =
        -(κ (m + 1) (update s c' true) (update (update s c true) c' true) ∘ₗ
          κ m s (update s c' true)))
    (h1 : ∀ s c, sg s c * sg s c = 1)
    (hanti : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      sg s c * sg (update s c true) c' = -(sg s c' * sg (update s c' true) c)) :
    ∃ ψ : ∀ m s, weight s = m → (H 0 (fun _ => false) ≃ₗ[R] H m s),
      (∀ h x, ψ 0 (fun _ => false) h x = x) ∧
      ∀ m s t c (hs : weight s = m) (ht : weight t = m + 1), s c = false →
        t = update s c true → ∀ x, κ m s t (ψ m s hs x) = sg s c • ψ (m + 1) t ht x := by
  refine ⟨fun m s hs => LinearEquiv.ofBijective (normalFormMap κ sg m s)
    (bijective_normalFormMap hbij h1 m s hs), fun _ x => normalFormMap_zero κ sg x,
    fun m s t c hs _ hc ht x => ?_⟩
  subst ht
  exact normalFormMap_edge hsq h1 hanti m s c hs hc x

/-- **The normal form is natural.**  Let two cubes of modules have identifications `ψ` and
`ψ'` with the modules at the vertex `0` that carry the maps of the edges to the signs `sg`,
and let `f` be a family of linear maps between the two cubes that commutes with the maps of the
edges.  Then `f` commutes with the identifications: in the coordinates `ψ` and `ψ'` it is the
map `f` at the vertex `0`, at every vertex. -/
theorem map_normalForm {H' : ℕ → (Fin n → Bool) → Type*} [∀ m s, AddCommGroup (H' m s)]
    [∀ m s, Module R (H' m s)] (κ' : ∀ m s t, H' m s →ₗ[R] H' (m + 1) t)
    (h1 : ∀ s c, sg s c * sg s c = 1)
    (ψ : ∀ m s, weight s = m → (H 0 (fun _ => false) ≃ₗ[R] H m s))
    (ψ' : ∀ m s, weight s = m → (H' 0 (fun _ => false) ≃ₗ[R] H' m s))
    (hψ0 : ∀ h x, ψ 0 (fun _ => false) h x = x) (hψ'0 : ∀ h x, ψ' 0 (fun _ => false) h x = x)
    (hψ : ∀ m s t c (hs : weight s = m) (ht : weight t = m + 1), s c = false →
      t = update s c true → ∀ x, κ m s t (ψ m s hs x) = sg s c • ψ (m + 1) t ht x)
    (hψ' : ∀ m s t c (hs : weight s = m) (ht : weight t = m + 1), s c = false →
      t = update s c true → ∀ x, κ' m s t (ψ' m s hs x) = sg s c • ψ' (m + 1) t ht x)
    (f : ∀ m s, H m s →ₗ[R] H' m s)
    (hf : ∀ m s t c, weight s = m → s c = false → t = update s c true → ∀ x,
      f (m + 1) t (κ m s t x) = κ' m s t (f m s x))
    (m : ℕ) (s : Fin n → Bool) (hs : weight s = m) (x : H 0 (fun _ => false)) :
    f m s (ψ m s hs x) = ψ' m s hs (f 0 (fun _ => false) x) := by
  induction m generalizing s with
  | zero =>
    have hs0 := eq_of_weight_eq_zero hs
    subst hs0
    rw [hψ0, hψ'0]
  | succ m ih =>
    obtain ⟨c, hc⟩ := exists_eq_true_of_weight_pos (s := s) (by omega)
    have hrc : update s c false c = false := update_self _ _ _
    have hrs : s = update (update s c false) c true := (update_update_false_true hc).symm
    have hwr : weight (update s c false) = m := by
      have := weight_update_false hc
      omega
    have e1 := hψ m _ s c hwr hs hrc hrs x
    have e2 := hψ' m _ s c hwr hs hrc hrs (f 0 (fun _ => false) x)
    have e3 := hf m _ s c hwr hrc hrs (ψ m _ hwr x)
    have e4 := ih _ hwr
    have h5 : ψ (m + 1) s hs x = sg (update s c false) c •
        κ m (update s c false) s (ψ m _ hwr x) := by
      rw [e1, smul_smul, h1, one_smul]
    rw [h5, map_zsmul, e3, e4, e2, smul_smul, h1, one_smul]

end CubeSigns
