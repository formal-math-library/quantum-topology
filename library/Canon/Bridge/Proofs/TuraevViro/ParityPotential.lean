/-
Parities on the edges of a gluing of tetrahedra that come from parities on its vertices.
-/
import Canon.Bridge.Proofs.TuraevViro.ParityComponents
import Canon.Lemmas.Topology.CechHolonomyPath
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Cocycles modulo two on a gluing of tetrahedra

Let signs be given on the edges of a gluing of truncated tetrahedra, with product `1` round every
face. Relative to a vertex of each tetrahedron they give signs at the corners, which glued faces
match up to a sign of the face. A vector of functions on the tetrahedra, one component for every
vertex, edge, face and tetrahedron, changes by that sign under the gluing and nowhere vanishes, so
it is a system of local primitives on the glued space, the holonomy of which vanishes on the
truncation triangles. When every sign representation of the fundamental group that is trivial on
them is trivial, the signs on the edges are the products of signs at the vertices, ideal ones
included.

## Main results

* `Topology.LocalPrimitives.hol_eq_of_eventually`: holonomy computed by a local lift.
* `Canon.TetrahedralGluing.exists_vertexSign`: the signs at the vertices.
* `Canon.TetrahedralGluing.vertex_eq_of_isPreconnected`: a connected set of points of the
  truncation triangles meets those of one vertex only.
* `Canon.TetrahedralGluing.vertexSign_eq_or_eq_neg`: they are unique up to one sign.
-/

noncomputable section

open Set Filter Topology unitInterval

/-- The holonomy of a path is the ratio of the ends of any function along it that is locally a
constant multiple of a local primitive. -/
theorem Topology.LocalPrimitives.hol_eq_of_eventually {ι X G : Type*} [TopologicalSpace X]
    [Group G] (c : Topology.LocalPrimitives ι X G) {x y : X} (γ : Path x y) (val : I → G)
    (h : ∀ t₀, ∃ a, γ t₀ ∈ c.U a ∧
      ∀ᶠ s in 𝓝 t₀, val s * (c.g a (γ s))⁻¹ = val t₀ * (c.g a (γ t₀))⁻¹) :
    c.hol γ = (val 0)⁻¹ * val 1 := by
  have hloc : IsLocallyConstant fun t => (c.lift γ t).val * (val t)⁻¹ := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
    obtain ⟨a, ha, hv⟩ := h t₀
    filter_upwards [c.eventually_lift_val_eq γ t₀ a ha, hv] with s hl hs
    have e : val s = val t₀ * (c.g a (γ t₀))⁻¹ * c.g a (γ s) := by
      rw [← hs, inv_mul_cancel_right]
    rw [hl, e]
    group
  have h01 := hloc.apply_eq_of_preconnectedSpace (0 : I) 1
  simp only [c.lift_zero_val γ, one_mul] at h01
  exact (eq_mul_of_mul_inv_eq h01.symm)

namespace Canon.TetrahedralGluing

variable (T : TetrahedralGluing)

/-- The sign of a non-zero real number. -/
def unitSign (x : ℝ) : ℤˣ := if 0 < x then 1 else -1

theorem unitSign_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    unitSign (x * y) = unitSign x * unitSign y := by
  rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy
  · simp [unitSign, mul_pos_of_neg_of_neg hx hy, not_lt.2 hx.le, not_lt.2 hy.le]
  · simp [unitSign, not_lt.2 (mul_neg_of_neg_of_pos hx hy).le, not_lt.2 hx.le, hy]
  · simp [unitSign, not_lt.2 (mul_neg_of_pos_of_neg hx hy).le, not_lt.2 hy.le, hx]
  · simp [unitSign, mul_pos hx hy, hx, hy]

theorem unitSign_intCast (u : ℤˣ) : unitSign ((u : ℤ) : ℝ) = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [unitSign]

theorem eventually_unitSign_eq {Y : Type*} [TopologicalSpace Y] {f : Y → ℝ} (hf : Continuous f)
    {y : Y} (hy : f y ≠ 0) :
    ∀ᶠ z in 𝓝 y, f z ≠ 0 ∧ unitSign (f z) = unitSign (f y) := by
  rcases lt_or_gt_of_ne hy with h | h
  · filter_upwards [hf.continuousAt.eventually (eventually_lt_nhds h)] with z hz
    exact ⟨hz.ne, by simp [unitSign, not_lt.2 hz.le, not_lt.2 h.le]⟩
  · filter_upwards [hf.continuousAt.eventually (eventually_gt_nhds h)] with z hz
    exact ⟨hz.ne', by simp [unitSign, hz, h]⟩

/-- **Cocycles modulo two are coboundaries.** Signs on the edges with product `1` round every face
are products of signs at the vertices, when every homomorphism to `±1` of the fundamental group is
trivial as soon as it is trivial on the loops in the truncation triangles, at any point, joined to
the base point by any path. -/
theorem exists_vertexSign {sgn : T.Tetrahedron → ℤˣ} (hsgn : T.IsSigned sgn)
    [PathConnectedSpace T.GluedSpace] {x₀ : T.GluedSpace}
    (hπ : ∀ Φ : FundamentalGroup T.GluedSpace x₀ →* ℤˣ,
      (∀ (y : T.GluedSpace) (α : Path x₀ y) (γ : Path y y), (∀ t, γ t ∈ T.truncationTriangles) →
        Φ (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (α.trans (γ.trans α.symm)))) = 1) → Φ = 1)
    (ε : T.Edge → ℤˣ)
    (hε : ∀ f, ε (T.faceEdge f 0) * ε (T.faceEdge f 1) * ε (T.faceEdge f 2) = 1) :
    ∃ g : T.Vertex → ℤˣ, ∀ t a b (h : a ≠ b),
      ε (T.edge t a b h) = g (T.vertex t a) * g (T.vertex t b) := by
  classical
  -- signs at the corners, relative to the vertex `0`
  let s : T.Tetrahedron → Fin 4 → ℤˣ := fun t a =>
    if h : (0 : Fin 4) ≠ a then ε (T.edge t 0 a h) else 1
  have hcomm : ∀ t a b (h : a ≠ b), T.edge t b a h.symm = T.edge t a b h := fun t a b h =>
    congrArg (Quot.mk _) (Prod.ext rfl (Subtype.ext Sym2.eq_swap))
  have hsε : ∀ t a b (h : a ≠ b), ε (T.edge t a b h) = s t a * s t b := by
    intro t
    have c : ∀ u v w : ℤˣ, u * v * w = 1 → u = v * w ∧ v = u * w ∧ w = u * v := by decide
    obtain ⟨f30, f31, f32⟩ := T.faceEdge_three t
    obtain ⟨f20, f21, f22⟩ := T.faceEdge_two t
    obtain ⟨f10, f11, f12⟩ := T.faceEdge_one t
    have e3 := hε (t, 3); rw [f30, f31, f32] at e3
    have e2 := hε (t, 2); rw [f20, f21, f22] at e2
    have e1 := hε (t, 1); rw [f10, f11, f12] at e1
    have s0 : s t 0 = 1 := dif_neg (not_not.2 rfl)
    have sa : ∀ a (h : (0 : Fin 4) ≠ a), s t a = ε (T.edge t 0 a h) := fun a h => dif_pos h
    have key : ∀ a b (h : a ≠ b), a < b → ε (T.edge t a b h) = s t a * s t b := by
      intro a b h hlt
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ :
          a = 0 ∧ b = 1 ∨ a = 0 ∧ b = 2 ∨ a = 0 ∧ b = 3 ∨ a = 1 ∧ b = 2 ∨
            a = 1 ∧ b = 3 ∨
            a = 2 ∧ b = 3 := by
        revert hlt
        clear h
        revert a b
        decide
      · rw [s0, one_mul, sa]
      · rw [s0, one_mul, sa]
      · rw [s0, one_mul, sa]
      · rw [sa 1 (by decide), sa 2 (by decide), mul_comm]
        exact (c _ _ _ e3).1
      · rw [sa 1 (by decide), sa 3 (by decide), mul_comm]
        exact (c _ _ _ e2).1
      · rw [sa 2 (by decide), sa 3 (by decide), mul_comm]
        exact (c _ _ _ e1).1
    intro a b h
    rcases lt_or_gt_of_ne h with hlt | hlt
    · exact key a b h hlt
    · rw [← hcomm t a b h, key b a h.symm hlt, mul_comm]
  have hδ : ∀ f : T.Tetrahedron × Fin 4, ∃ d : ℤˣ, ∀ b, b ≠ f.2 →
      s (T.partner f).1 (T.vertexMap f b) = d * s f.1 b := by
    rintro ⟨t, i⟩
    obtain ⟨b₀, hb₀⟩ := exists_ne i
    refine ⟨s (T.partner (t, i)).1 (T.vertexMap (t, i) b₀) * s t b₀, fun b hb => ?_⟩
    rcases eq_or_ne b b₀ with rfl | hne
    · rw [mul_assoc, Int.units_mul_self, mul_one]
    have he : T.edge (T.partner (t, i)).1 (T.vertexMap (t, i) b) (T.vertexMap (t, i) b₀)
        ((T.vertexMap (t, i)).injective.ne hne) = T.edge t b b₀ hne := by
      refine (Quot.sound ⟨i, ?_, rfl, by simp⟩).symm
      simpa [Sym2.mem_iff] using ⟨Ne.symm hb, Ne.symm hb₀⟩
    have h1 := hsε (T.partner (t, i)).1 _ _ ((T.vertexMap (t, i)).injective.ne hne)
    rw [he, hsε t b b₀ hne] at h1
    have c : ∀ u v w z : ℤˣ, u * v = w * z → w = z * v * u := by decide
    exact c _ _ _ _ h1
  choose δ hδ using hδ
  obtain ⟨κ, V, hV, hV0, hrel⟩ :=
    T.exists_components s hsgn (δ := δ) fun t i b hb => hδ (t, i) b hb
  -- products of two components, and of one with the corner sign near the truncation triangles
  let w : T.TruncatedPieces → ℝ := fun p => ∑ a,
    if T.IsIdealCorner p.1.1 a then max (T.coordinate p a - 1 / 3) 0 * ((s p.1.1 a : ℤ) : ℝ)
    else 0
  have hwrel : ∀ p q i, T.coordinate p i = 0 → q.1.1 = (T.partner (p.1.1, i)).1 →
      (∀ v, T.coordinate q (T.vertexMap (p.1.1, i) v) = T.coordinate p v) →
      w q = ((δ (p.1.1, i) : ℤ) : ℝ) * w p := by
    intro p q i hi hq hcoord
    simp only [w]
    rw [Finset.mul_sum, ← Equiv.sum_comp (T.vertexMap (p.1.1, i))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hcoord]
    by_cases ha : a = i
    · rw [ha, hi]; norm_num
    · rw [hq, hδ (p.1.1, i) a ha, ← T.isIdealCorner_glue (p.1.1, i) a ha]
      split <;> push_cast <;> ring
  have hdesc : ∀ F G : T.TruncatedPieces → ℝ, Continuous F → Continuous G →
      (∀ p q i, T.coordinate p i = 0 → q.1.1 = (T.partner (p.1.1, i)).1 →
        (∀ v, T.coordinate q (T.vertexMap (p.1.1, i) v) = T.coordinate p v) →
        F q = ((δ (p.1.1, i) : ℤ) : ℝ) * F p) →
      (∀ p q i, T.coordinate p i = 0 → q.1.1 = (T.partner (p.1.1, i)).1 →
        (∀ v, T.coordinate q (T.vertexMap (p.1.1, i) v) = T.coordinate p v) →
        G q = ((δ (p.1.1, i) : ℤ) : ℝ) * G p) →
      ∃ H : T.GluedSpace → ℝ, Continuous H ∧ ∀ p, H (T.proj p) = F p * G p := by
    intro F G hF hG hFr hGr
    refine ⟨Quot.lift (fun p => F p * G p) ?_, continuous_quot_lift _ (hF.mul hG), fun p => rfl⟩
    rintro p q ⟨i, hi, hq, hcoord⟩
    rw [hFr p q i hi hq hcoord, hGr p q i hi hq hcoord]
    rcases Int.units_eq_one_or (δ (p.1.1, i)) with h | h <;> rw [h] <;> simp
  have hw : Continuous w := by
    exact T.continuous_piecewise (g := fun t x => ∑ a,
      if T.IsIdealCorner t a then max (x a - 1 / 3) 0 * ((s t a : ℤ) : ℝ) else 0) fun t =>
      continuous_finsetSum _ fun a _ => by split_ifs <;> fun_prop
  choose P hP hP' using fun k l => hdesc (V k) (V l) (hV k) (hV l) (hrel k) (hrel l)
  choose W hW hW' using fun k => hdesc w (V k) hw (hV k) hwrel (hrel k)
  let rep : T.GluedSpace → T.TruncatedPieces := Function.surjInv T.surjective_proj
  have hrep : ∀ x, T.proj (rep x) = x := Function.surjInv_eq T.surjective_proj
  have hPmk : ∀ k p, P k k (T.proj p) ≠ 0 ↔ V k p ≠ 0 := fun k p => by
    rw [hP']; simp
  let c : Topology.LocalPrimitives κ T.GluedSpace ℤˣ :=
    { U := fun k => {x | P k k x ≠ 0}
      g := fun k x => unitSign (V k (rep x))
      isOpen_U := fun k => isOpen_ne_fun (hP k k) continuous_const
      exists_mem_U := fun x => by
        obtain ⟨k, hk⟩ := hV0 (rep x)
        exact ⟨k, by rw [← hrep x]; exact (hPmk k _).2 hk⟩
      eventually_eq := fun k l x hk hl => by
        have key : ∀ y, P k k y ≠ 0 → P l l y ≠ 0 →
            unitSign (V l (rep y)) * (unitSign (V k (rep y)))⁻¹ = unitSign (P l k y) ∧
              P l k y ≠ 0 := fun y hk hl => by
          rw [← hrep y, hPmk] at hk hl
          have e : P l k y = V l (rep y) * V k (rep y) := by rw [← hP', hrep]
          rw [Int.units_inv_eq_self, ← unitSign_mul hl hk, e]
          exact ⟨rfl, mul_ne_zero hl hk⟩
        obtain ⟨hx, hx0⟩ := key x hk hl
        refine ⟨_, eventually_unitSign_eq (hP l k) hx0, fun y hy hky hly => ?_⟩
        rw [(key y hky hly).1, hx, hy.2] }
  -- the sign of a point of a piece against its representative
  let τ : T.TruncatedPieces → ℤˣ := fun p => unitSign (V (hV0 p).choose p) *
    c.g (hV0 p).choose (T.proj p)
  have hτ : ∀ k p, V k p ≠ 0 → τ p = unitSign (V k p) * c.g k (T.proj p) := by
    intro k p hk
    set l := (hV0 p).choose
    have hl : V l p ≠ 0 := (hV0 p).choose_spec
    set q := rep (T.proj p)
    have hq : T.proj q = T.proj p := hrep _
    have hkq : V k q ≠ 0 := (hPmk k q).1 (by rw [hq]; exact (hPmk k p).2 hk)
    have hlq : V l q ≠ 0 := (hPmk l q).1 (by rw [hq]; exact (hPmk l p).2 hl)
    have e : V l p * V k p = V l q * V k q := by rw [← hP', ← hP', hq]
    have e' := congrArg unitSign e
    rw [unitSign_mul hl hk, unitSign_mul hlq hkq] at e'
    show unitSign (V l p) * unitSign (V l q) = unitSign (V k p) * unitSign (V k q)
    have c4 : ∀ u v w z : ℤˣ, u * v = w * z → u * w = v * z := by decide
    exact c4 _ _ _ _ e'
  have hseg : ∀ {p q : T.TruncatedPieces}, p.1.1 = q.1.1 →
      ∃ γ : Path (T.proj p) (T.proj q),
        c.hol γ = τ p * τ q := by
    intro p q h
    obtain ⟨γ, -⟩ := T.joined_of_fst_eq h
    refine ⟨γ.map T.continuous_proj, ?_⟩
    rw [c.hol_eq_of_eventually _ (fun t => τ (γ t)) fun t => ?_, Int.units_inv_eq_self,
      γ.source, γ.target]
    obtain ⟨k, hk⟩ := hV0 (γ t)
    refine ⟨k, (hPmk k _).2 hk, ?_⟩
    filter_upwards [eventually_unitSign_eq ((hV k).comp γ.continuous) hk] with u hu
    show τ (γ u) * (c.g k (T.proj (γ u)))⁻¹ =
      τ (γ t) * (c.g k (T.proj (γ t)))⁻¹
    rw [hτ k _ hu.1, hτ k _ hk, mul_inv_cancel_right, mul_inv_cancel_right]
    exact hu.2
  -- the holonomy vanishes
  let Φ : FundamentalGroup T.GluedSpace x₀ →* ℤˣ :=
    { toFun := fun γ => c.holHom x₀ (MulOpposite.op γ)
      map_one' := map_one _
      map_mul' := fun γ γ' => by rw [MulOpposite.op_mul, map_mul, mul_comm] }
  have hΦ : Φ = 1 := hπ Φ fun y α γ hγ => by
    show c.hol (α.trans (γ.trans α.symm)) = 1
    have hne : ∀ p : T.TruncatedPieces, T.proj p ∈ T.truncationTriangles →
        ∀ k, V k p ≠ 0 → W k (T.proj p) ≠ 0 := by
      intro p hp k hk
      obtain ⟨p', v, he, hv, hv'⟩ := T.exists_of_mem_truncationTriangles hp
      rw [← he, hW']
      refine mul_ne_zero ?_ ((hPmk k p').1 (by rw [he]; exact (hPmk k p).2 hk))
      have hle : ∀ a, a ≠ v → T.coordinate p' a ≤ 1 / 3 := fun a ha => by
        have h : ∑ b, T.coordinate p' b = 1 := p'.1.2.2.2
        have h2 := Finset.add_le_sum (f := T.coordinate p') (fun b _ => p'.1.2.2.1 b)
          (Finset.mem_univ v) (Finset.mem_univ a) (Ne.symm ha)
        rw [h, hv'] at h2
        linarith
      simp only [w]
      rw [Finset.sum_eq_single v (fun a _ ha => by
        rw [max_eq_right (sub_nonpos.2 (hle a ha))]; simp) (by simp), if_pos hv, hv']
      norm_num
    have hk : ∀ t, ∃ k, V k (rep (γ t)) ≠ 0 := fun t => hV0 _
    let val : I → ℤˣ := fun t => unitSign (W (hk t).choose (γ t)) * c.g (hk t).choose (γ t)
    have hval : ∀ t k, V k (rep (γ t)) ≠ 0 → W k (γ t) ≠ 0 ∧
        val t = unitSign (W k (γ t)) * c.g k (γ t) := by
      intro t k hkt
      set l := (hk t).choose
      have hlt : V l (rep (γ t)) ≠ 0 := (hk t).choose_spec
      have hmem : T.proj (rep (γ t)) ∈ T.truncationTriangles := by
        rw [hrep]; exact hγ t
      have hWk := hne _ hmem k hkt
      have hWl := hne _ hmem l hlt
      have e1 : W k (γ t) = w (rep (γ t)) * V k (rep (γ t)) := by rw [← hW', hrep]
      have e2 : W l (γ t) = w (rep (γ t)) * V l (rep (γ t)) := by rw [← hW', hrep]
      rw [hrep, e1] at hWk
      rw [hrep, e2] at hWl
      refine ⟨e1 ▸ hWk, ?_⟩
      show unitSign (W l (γ t)) * unitSign (V l (rep (γ t))) = _ * unitSign (V k (rep (γ t)))
      rw [e1, e2, unitSign_mul (left_ne_zero_of_mul hWl) hlt,
        unitSign_mul (left_ne_zero_of_mul hWk) hkt, mul_assoc, Int.units_mul_self, mul_assoc,
        Int.units_mul_self]
    rw [c.hol_trans, c.hol_trans, c.hol_symm, c.hol_eq_of_eventually γ val fun t => ?_]
    · rw [← mul_assoc, mul_right_comm, mul_inv_cancel, one_mul]
      obtain ⟨k, hk0⟩ := hk 0
      have hk1 : V k (rep (γ 1)) ≠ 0 := by rwa [γ.target, ← γ.source]
      rw [(hval 0 k hk0).2, (hval 1 k hk1).2, γ.source, γ.target, inv_mul_cancel]
    · obtain ⟨k, hkt⟩ := hk t
      have hkU : γ t ∈ c.U k := by
        show P k k (γ t) ≠ 0
        rw [← hrep (γ t)]; exact (hPmk k _).2 hkt
      refine ⟨k, hkU, ?_⟩
      filter_upwards [eventually_unitSign_eq ((hW k).comp γ.continuous) (hval t k hkt).1,
        γ.continuous.continuousAt.preimage_mem_nhds ((c.isOpen_U k).mem_nhds hkU)] with u hu hu'
      have hku : V k (rep (γ u)) ≠ 0 := (hPmk k _).1 (by rw [hrep]; exact hu')
      rw [(hval u k hku).2, (hval t k hkt).2, mul_inv_cancel_right, mul_inv_cancel_right]
      exact hu.2
  have hhol : ∀ {x y : T.GluedSpace} (γ γ' : Path x y), c.hol γ = c.hol γ' := by
    intro x y γ γ'
    let α := PathConnectedSpace.somePath x₀ x
    have h : ∀ μ : Path x₀ x₀, c.hol μ = 1 := fun μ =>
      DFunLike.congr_fun hΦ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ))
    have h1 := h (((α.trans γ).trans γ'.symm).trans α.symm)
    rw [c.hol_trans, c.hol_trans, c.hol_trans, c.hol_symm, c.hol_symm] at h1
    have c3 : ∀ a b d : ℤˣ, a * b * d⁻¹ * a⁻¹ = 1 → b = d := by decide
    exact c3 _ _ _ h1
  let Ψ : T.TruncatedPieces → ℤˣ := fun p =>
    c.hol (PathConnectedSpace.somePath x₀ (T.proj p)) * τ p
  have hΨ : ∀ {p q : T.TruncatedPieces}, p.1.1 = q.1.1 → Ψ p = Ψ q := by
    intro p q h
    obtain ⟨γ, hγ⟩ := hseg h
    show _ * τ p = _ * τ q
    rw [hhol (PathConnectedSpace.somePath x₀ (T.proj q))
      ((PathConnectedSpace.somePath x₀ (T.proj p)).trans γ), c.hol_trans, hγ,
      mul_assoc, mul_assoc, Int.units_mul_self, mul_one]
  let ψ : T.Tetrahedron → ℤˣ := fun t => Ψ (T.faceCentre t 0)
  have hψ : ∀ t i, ψ (T.partner (t, i)).1 = δ (t, i) * ψ t := by
    intro t i
    set p := T.faceCentre t i
    set q := T.faceCentre (T.partner (t, i)).1 (T.partner (t, i)).2
    have he : (T.proj p) = T.proj q := T.mk_faceCentre t i
    have h1 : ψ t = Ψ p := hΨ rfl
    have h2 : ψ (T.partner (t, i)).1 = Ψ q := hΨ rfl
    obtain ⟨k, hk⟩ := hV0 p
    have hr : V k q = ((δ (t, i) : ℤ) : ℝ) * V k p := by
      refine hrel k p q i (if_pos rfl) rfl fun v => ?_
      show (if T.vertexMap (t, i) v = (T.partner (t, i)).2 then (0 : ℝ) else 1 / 3) =
        if v = i then 0 else 1 / 3
      rw [← T.vertexMap_opposite (t, i)]
      exact if_congr (T.vertexMap (t, i)).injective.eq_iff rfl rfl
    have hkq : V k q ≠ 0 := by rw [hr]; exact mul_ne_zero (by simp) hk
    have hτq : τ q = δ (t, i) * τ p := by
      rw [hτ k q hkq, hτ k p hk, he, hr, unitSign_mul (by simp) hk, unitSign_intCast, mul_assoc]
    have hsp : c.hol (PathConnectedSpace.somePath x₀ (T.proj p)) =
        c.hol (PathConnectedSpace.somePath x₀ (T.proj q)) := by
      rw [he]
    rw [h1, h2]
    show _ * τ q = _ * (_ * τ p)
    rw [hτq, hsp, mul_left_comm]
  refine ⟨Quot.lift (fun z => s z.1 z.2 * ψ z.1) ?_, fun t a b h => ?_⟩
  · rintro ⟨t, b⟩ _ ⟨i, hib, rfl⟩
    show s t b * ψ t = s (T.partner (t, i)).1 (T.vertexMap (t, i) b) * ψ (T.partner (t, i)).1
    rw [hψ, hδ (t, i) b (Ne.symm hib)]
    have c3 : ∀ d u v : ℤˣ, u * v = d * u * (d * v) := by decide
    exact c3 _ _ _
  · rw [hsε t a b h]
    show _ = s t a * ψ t * (s t b * ψ t)
    have c3 : ∀ d u v : ℤˣ, u * v = u * d * (v * d) := by decide
    exact c3 _ _ _

/-- Two systems of signs at the vertices with the same products along the edges are equal or
opposite, on a connected gluing. -/
theorem vertexSign_eq_or_eq_neg [PreconnectedSpace T.GluedSpace] {g g' : T.Vertex → ℤˣ}
    (h : ∀ t a b, a ≠ b →
      g (T.vertex t a) * g (T.vertex t b) = g' (T.vertex t a) * g' (T.vertex t b)) :
    g' = g ∨ g' = -g := by
  have hq : ∀ t a b, g (T.vertex t a) * g' (T.vertex t a) =
      g (T.vertex t b) * g' (T.vertex t b) := fun t a b => by
    rcases eq_or_ne a b with rfl | hab
    · rfl
    · have c4 : ∀ u v w z : ℤˣ, u * v = w * z → u * w = v * z := by decide
      exact c4 _ _ _ _ (h t a b hab)
  let F : T.GluedSpace → ℤˣ := Quot.lift
    (fun p => g (T.vertex p.1.1 0) * g' (T.vertex p.1.1 0)) fun p q ⟨i, _, hq', _⟩ => by
      obtain ⟨b, hb⟩ := exists_ne i
      rw [hq p.1.1 0 b, hq q.1.1 0 (T.vertexMap (p.1.1, i) b), hq',
        show T.vertex p.1.1 b = T.vertex (T.partner (p.1.1, i)).1 (T.vertexMap (p.1.1, i) b) from
          Quot.sound ⟨i, Ne.symm hb, rfl⟩]
  let : TopologicalSpace ℤˣ := ⊥
  have : DiscreteTopology ℤˣ := ⟨rfl⟩
  have hF : IsLocallyConstant F := (IsLocallyConstant.iff_continuous F).2
    (continuous_quot_lift _ (T.continuous_piecewise
      (g := fun t _ => g (T.vertex t 0) * g' (T.vertex t 0)) fun _ => continuous_const))
  have key : ∀ x y, g x * g' x = g y * g' y := by
    rintro ⟨t, a⟩ ⟨t', b⟩
    show g (T.vertex t a) * g' (T.vertex t a) = g (T.vertex t' b) * g' (T.vertex t' b)
    rw [hq t a 0, hq t' b 0]
    exact hF.apply_eq_of_preconnectedSpace (T.proj (T.faceCentre t 0))
      (T.proj (T.faceCentre t' 0))
  rcases isEmpty_or_nonempty T.Vertex with he | ⟨⟨x⟩⟩
  · exact Or.inl (funext fun x => (he.false x).elim)
  have c2 : ∀ u v d : ℤˣ, u * v = d → v = d * u := by decide
  rcases Int.units_eq_one_or (g x * g' x) with h1 | h1
  · exact Or.inl (funext fun y => by rw [c2 _ _ _ ((key y x).trans h1), one_mul])
  · exact Or.inr (funext fun y => by rw [c2 _ _ _ ((key y x).trans h1), Pi.neg_apply, neg_one_mul])

/-- Two points of a preconnected set of truncation triangles lie in triangles at one vertex. -/
theorem vertex_eq_of_isPreconnected {B : Set T.GluedSpace} (hB : IsPreconnected B)
    (hsub : B ⊆ T.truncationTriangles) {p p' : T.TruncatedPieces} {a a' : Fin 4}
    (ha : T.IsIdealCorner p.1.1 a) (hp : T.coordinate p a = 2 / 3) (hpB : T.proj p ∈ B)
    (ha' : T.IsIdealCorner p'.1.1 a') (hp' : T.coordinate p' a' = 2 / 3) (hpB' : T.proj p' ∈ B) :
    T.vertex p.1.1 a = T.vertex p'.1.1 a' := by
  obtain ⟨x, hxdef⟩ : ∃ x, T.vertex p.1.1 a = x := ⟨_, rfl⟩
  rw [hxdef]
  classical
  let F : T.GluedSpace → ℝ := Quot.lift
    (fun p => ∑ b, if T.IsIdealCorner p.1.1 b ∧ T.vertex p.1.1 b = x then
      max (T.coordinate p b - 1 / 3) 0 else 0) (by
    rintro p q ⟨i, hi, hq, hcoord⟩
    show _ = ∑ b, _
    rw [← Equiv.sum_comp (T.vertexMap (p.1.1, i))
      (fun b => if T.IsIdealCorner q.1.1 b ∧ T.vertex q.1.1 b = x then
        max (T.coordinate q b - 1 / 3) 0 else 0)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [coordinate] at hi hcoord ⊢
    rw [hcoord]
    by_cases hb : b = i
    · subst hb; rw [hi]; norm_num
    · rw [hq, ← T.isIdealCorner_glue (p.1.1, i) b hb,
        show T.vertex p.1.1 b = T.vertex (T.partner (p.1.1, i)).1 (T.vertexMap (p.1.1, i) b) from
          Quot.sound ⟨i, Ne.symm hb, rfl⟩])
  have hF : Continuous F := by
    exact continuous_quot_lift _ (T.continuous_piecewise (g := fun t' u => ∑ b,
      if T.IsIdealCorner t' b ∧ T.vertex t' b = x then max (u b - 1 / 3) 0 else 0)
      fun t' => continuous_finsetSum _ fun b _ => by split_ifs <;> fun_prop)
  have hval : ∀ (p : T.TruncatedPieces) v, T.IsIdealCorner p.1.1 v →
      T.coordinate p v = 2 / 3 →
      F (T.proj p) = if T.vertex p.1.1 v = x then 1 / 3 else 0 := by
    intro p v hv hv'
    show ∑ b, _ = _
    rw [Finset.sum_eq_single v (fun b _ hb => ?_) (by simp)]
    · rw [hv']; simp [hv]; norm_num
    · have h : ∑ b, T.coordinate p b = 1 := p.1.2.2.2
      have h2 := Finset.add_le_sum (f := T.coordinate p) (fun b _ => p.1.2.2.1 b)
        (Finset.mem_univ v) (Finset.mem_univ b) (Ne.symm hb)
      rw [h, hv'] at h2
      split
      · exact max_eq_right (by linarith)
      · rfl
  have h : F (T.proj p) = F (T.proj p') := by
    by_contra hne
    rw [hval p a ha hp, hval p' a' ha' hp', if_pos hxdef] at hne
    have hv : T.vertex p'.1.1 a' ≠ x := fun e => hne (by rw [if_pos e])
    have h0 := hval p' a' ha' hp'
    rw [if_neg hv] at h0
    have h1 := hval p a ha hp
    rw [if_pos hxdef] at h1
    have hmem := (hB.image F hF.continuousOn).Icc_subset
      (mem_image_of_mem F hpB') (mem_image_of_mem F hpB)
    rw [h0, h1] at hmem
    obtain ⟨z, hz, hz'⟩ := hmem (show (1 / 6 : ℝ) ∈ Icc 0 (1 / 3) by norm_num)
    obtain ⟨q, v, rfl, hv, hv'⟩ := T.exists_of_mem_truncationTriangles (hsub hz)
    rw [hval q v hv hv'] at hz'
    split at hz' <;> norm_num at hz'
  rw [hval p a ha hp, hval p' a' ha' hp', if_pos hxdef] at h
  by_contra hne
  rw [if_neg (Ne.symm hne)] at h
  norm_num at h

end Canon.TetrahedralGluing
