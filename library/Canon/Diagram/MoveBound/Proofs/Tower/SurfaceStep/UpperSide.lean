/-
The source of a map of surfaces refined to single letters and midpoints.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Midpoints
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Mirror
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Pullback
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Spine
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Sides

/-!
# The upper side

The values of the spine pulled back to a mirror of the boundary have bounded norms: the offsets on
the boundary are products along short paths.  So boundedly many midpoints leave single letters and
then marks.  As null images come from null loops, the result has potentials; with a match of the
boundaries it is lettered.

## Main results

* `LowDimensionalTopology.Tower.le_card_mul_of_linked`: a bound along linked edges.
* `LowDimensionalTopology.Tower.exists_upperSide`: **the upper side**.
* `LowDimensionalTopology.Tower.IsBoundaryMatch.isLetteredSurface`: it is lettered.
-/

open Set Finset Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A function that grows by at most `C` along edges and starts from zero is bounded by the
vertices. -/
theorem le_card_mul_of_linked {α : Type*} {E : Finset (Finset α)} {X : Finset α}
    (hEX : ∀ e ∈ E, e ⊆ X) (N : α → ℕ) {C : ℕ}
    (hstep : ∀ e ∈ E, ∀ a ∈ e, ∀ b ∈ e, N a ≤ N b + C) {x v : α} (hx : x ∈ X) (hv : N v = 0)
    (h : Relation.ReflTransGen (EdgeLinked E) x v) : N x ≤ X.card * C := by
  classical
  have key : ∀ k, k * C < N x → ∃ y ∈ X, k * C < N y ∧ N y ≤ (k + 1) * C := by
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun k hk => by omega
    | @head a c hac _ ih =>
      intro k hk
      obtain ⟨e, he, hae, hce⟩ := hac
      rcases Nat.lt_or_ge (k * C) (N c) with h | h
      · exact ih (hEX e he hce) k h
      · refine ⟨a, hx, hk, ?_⟩
        have := hstep e he a hae c hce
        rw [Nat.add_one_mul]
        omega
  by_contra hlt
  have hlt' : X.card * C < N x := Nat.lt_of_not_le hlt
  have hk : ∀ k ∈ Finset.range (X.card + 1), k * C < N x := fun k hk => lt_of_le_of_lt
    (Nat.mul_le_mul_right C (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) hlt'
  choose y hy using fun k => (show ∃ y, k ∈ Finset.range (X.card + 1) →
      y ∈ X ∧ k * C < N y ∧ N y ≤ (k + 1) * C by
    by_cases hkr : k ∈ Finset.range (X.card + 1)
    · obtain ⟨y, h⟩ := key k (hk k hkr)
      exact ⟨y, fun _ => h⟩
    · exact ⟨x, fun h => absurd h hkr⟩)
  have := Finset.card_le_card_of_injOn y (fun k hk => (hy k hk).1) fun k hk l hl heq => by
    rcases Nat.lt_trichotomy k l with h | h | h
    · have := (hy k hk).2.2
      have := (hy l hl).2.1
      have := Nat.mul_le_mul_right C (show k + 1 ≤ l from h)
      rw [heq] at *
      omega
    · exact h
    · have := (hy l hl).2.2
      have := (hy k hk).2.1
      have := Nat.mul_le_mul_right C (show l + 1 ≤ k from h)
      rw [heq] at *
      omega
  simp at this

section Values

variable {α κ : Type*} [DecidableEq κ]

/-- The product over a walk of short values is short. -/
theorem norm_walkProd_le (σ : α → α → FreeGroup κ) (C : ℕ) :
    ∀ w : List α, w.IsChain (fun x y => (σ x y).norm ≤ C) → (walkProd σ w).norm ≤ w.length * C
  | [], _ => by simp [walkProd]
  | [a], _ => by simp [walkProd_singleton]
  | a :: b :: w, hc => by
    obtain ⟨hab, hc'⟩ := List.isChain_cons_cons.1 hc
    have := norm_walkProd_le σ C (b :: w) hc'
    rw [walkProd_cons_cons, List.length_cons, Nat.add_one_mul]
    exact (FreeGroup.norm_mul_le _ _).trans (by omega)

variable [LinearOrder α] {K : Finset (Finset α)} {rank : Finset α → ℕ}
  {free : Finset α → Finset α}

/-- A value of a collapse is at most exponential. -/
theorem norm_collapseValue_le (hK : IsCollapse K rank free) (hS : IsSurface K) {x y : α}
    (h : triangleFill K x x y) : (collapseValue K free x y).norm ≤ 2 ^ K.card := by
  obtain ⟨wd, hwd, hlen⟩ := exists_isSpineWords hK hS
  obtain ⟨t, ht, hx, -, hy⟩ := h
  rw [← hwd.value t ht x hx y hy]
  exact FreeGroup.norm_mk_le.trans (hlen x y)

/-- The ends of the value of a walk in the triangles. -/
theorem letterEnds_walkProd_collapseValue : ∀ (w : List α) (x y : α), w.head? = some x →
    w.getLast? = some y → w.IsChain (fun a b => triangleFill K a a b) →
    letterEnds (walkProd (collapseValue K free) w) =
      Multiplicative.ofAdd (Pi.single x 1 + Pi.single y 1)
  | [], _, _, h, _, _ => by simp at h
  | [a], x, y, hx, hy, _ => by
    obtain rfl : a = x := by simpa using hx
    obtain rfl : a = y := by simpa using hy
    simp [walkProd_singleton, ZModModule.add_self]
  | a :: b :: w, x, y, hx, hy, hc => by
    obtain rfl : a = x := by simpa using hx
    obtain ⟨hab, hc'⟩ := List.isChain_cons_cons.1 hc
    rw [walkProd_cons_cons, map_mul, letterEnds_collapseValue hab,
      letterEnds_walkProd_collapseValue (b :: w) b y rfl
        (by simpa [List.getLast?_cons_cons] using hy) hc', ← ofAdd_add, add_assoc,
      ← add_assoc (Pi.single b 1 : α → ZMod 2), ZModModule.add_self, zero_add]

end Values

section Upper

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [LinearOrder W]
  {T T₁ : Finset (Finset V)} {R R₁ : Finset (Finset W)} {h f : V → W} {π : V → V → List W}
  {L A : ℕ} {rank : Finset W → ℕ} {free : Finset W → Finset W} {ρ₁ : W → W}
  {ω₁ : W → FreeGroup (W × W)} {ρt : V → V} {ωt : V → FreeGroup (W × W)}

/-- **The upper side.**  A mirror of the boundary of a refined spine is refined to single letters
and marks, with potentials and with the classes of the anchors. -/
theorem exists_upperSide (hTc : IsConnected T) (hR : IsSurface R)
    (hK : IsCollapse R rank free)
    (hπ : IsWalkMap (triangleFill T) (triangleFill R) L A f π)
    (hbij : BijOn h (TriangleSurface.vertices (boundary T))
      (TriangleSurface.vertices (boundary R)))
    (hTb : (boundary T).Nonempty)
    (hf : ∀ x ∈ TriangleSurface.vertices (boundary T), f x = h x)
    (hπb : ∀ e ∈ boundary T, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → π x y = [h x, h y])
    (hnull : ∀ (w : List V) (a : V), w.head? = some a → w.getLast? = some a →
      triangleFill T a a a → w.IsChain (fun x y => triangleFill T x x y) →
      (∃ n, MovesWithin (triangleFill R) n (walkImage f π w) [f a]) →
      ∃ n, MovesWithin (triangleFill T) n w [a])
    (hA₁ : IsAnchored R R₁ ρ₁)
    (hold : ∀ x ∈ TriangleSurface.vertices R, ρ₁ x = x ∧ ω₁ x = 1)
    (hnorm : ∀ e ∈ edges R₁, ∀ x ∈ e, ∀ y ∈ e,
      (transfer (collapseValue R free) ρ₁ ω₁ x y).norm ≤ 1)
    (hlink : ∀ x ∈ TriangleSurface.vertices R₁, ∃ v ∈ TriangleSurface.vertices R,
      Relation.ReflTransGen (EdgeLinked ((edges R₁).filter fun e =>
        ∀ a ∈ e, ∀ b ∈ e, transfer (collapseValue R free) ρ₁ ω₁ a b = 1)) x v)
    (hM : IsMirror T h f R₁ ρ₁ ω₁ T₁ ρt ωt) :
    ∃ (T₂ : Finset (Finset V)) (ρ₂ : V → V) (ω₂ : V → FreeGroup (W × W))
      (S : Finset (Finset V)) (ρ : V → V) (ω : V → FreeGroup (W × W)) (M : Finset V)
      (lab : V → W × W),
      HasUniqueWeights T₂ ∧ IsAnchored T T₂ ρ₂ ∧ boundary T₂ = boundary T₁ ∧
      (∀ x ∈ TriangleSurface.vertices (boundary T₁), ρ₂ x = ρt x ∧ ω₂ x = ωt x) ∧
      Disjoint (TriangleSurface.vertices T₂) M ∧
      TriangleSurface.vertices S = TriangleSurface.vertices T₂ ∪ M ∧
      (∀ x ∈ TriangleSurface.vertices T₂, ρ x = ρ₂ x ∧ ω x = ω₂ x) ∧
      (∀ w ∈ M, ∃ a b, ({a, b} : Finset V) ∈ edges T₂ ∧
        transfer (pullbackValue T (collapseValue R free) π) ρ₂ ω₂ a b = FreeGroup.of (lab w) ∧
          w = midpoint ℝ a b ∧ ρ w = ρ₂ a ∧ ω w = ω₂ a) ∧
      (∀ e, e ∈ boundary S ↔ ∃ x y, ({x, y} : Finset V) ∈ boundary T₂ ∧
        ((transfer (pullbackValue T (collapseValue R free) π) ρ₂ ω₂ x y = 1 ∧ e = {x, y}) ∨
          (transfer (pullbackValue T (collapseValue R free) π) ρ₂ ω₂ x y ≠ 1 ∧
            e = {midpoint ℝ x y, x}))) ∧
      IsSurface S ∧ IsConnected S ∧ HasUniqueWeights S ∧ IsAnchored T S ρ ∧
      (⋃ s ∈ S, convexHull ℝ (s : Set V)) = ⋃ t ∈ T, convexHull ℝ (t : Set V) ∧
      IsMarked S (transfer (pullbackValue T (collapseValue R free) π) ρ ω) M lab ∧
      (∀ e ∈ edges S, ∀ x ∈ e, ∀ y ∈ e, x ∉ M → y ∉ M →
        transfer (pullbackValue T (collapseValue R free) π) ρ ω x y = 1) ∧
      HasFlatPotentials S (transfer (pullbackValue T (collapseValue R free) π) ρ ω) ∧
      (∀ e ∈ edges S, ∀ x ∈ e, ∀ y ∈ e,
        Multiplicative.ofAdd (anchorClass f ρ ω x + anchorClass f ρ ω y) =
          letterEnds (transfer (pullbackValue T (collapseValue R free) π) ρ ω x y)) ∧
      S.card ≤ 7 * (7 ^ (2 * ((TriangleSurface.vertices R₁).card * 2 ^ R.card) +
        (L + 1) * 2 ^ R.card) *
          (3 * (T.card + 2 * (TriangleSurface.vertices R₁).card))) := by
  classical
  set σ := collapseValue R free with hσdef
  set φ := pullbackValue T σ π with hφdef
  set C := 2 ^ R.card with hC
  set n := (TriangleSurface.vertices R₁).card with hn
  have hσ : IsCocycle R σ := hK.isCocycle_collapseValue
  have hfR : ∀ a ∈ TriangleSurface.vertices T, triangleFill R (f a) (f a) (f a) := fun a ha =>
    triangleFill_map_of_boundary hTc hπ hbij hTb hf ha
  have hφ : IsCocycle T φ := isCocycle_pullbackValue hσ hπ hfR
  have hσC : ∀ {a b}, triangleFill R a a b → (σ a b).norm ≤ C := fun h =>
    norm_collapseValue_le hK hR h
  have hφC : ∀ a b, triangleFill T a a b → (φ a b).norm ≤ (L + 1) * C := fun a b hab => by
    obtain ⟨hch, hlen⟩ := hπ.walk a b hab
    rw [hφdef, pullbackValue, if_pos hab]
    exact (norm_walkProd_le σ C _ (hch.imp fun p q h => hσC h)).trans
      (Nat.mul_le_mul_right C hlen)
  have hω₁ : ∀ x ∈ TriangleSurface.vertices R₁, (ω₁ x).norm ≤ n * C := by
    intro x hx
    obtain ⟨v, hv, hl⟩ := hlink x hx
    refine le_card_mul_of_linked (X := TriangleSurface.vertices R₁) ?_ (fun y => (ω₁ y).norm)
      ?_ hx (by simp [(hold v hv).2]) hl
    · intro e he y hy
      obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 (Finset.mem_filter.1 he).1
      exact TriangleSurface.mem_vertices.2 ⟨t, ht, het hy⟩
    · intro e he a ha b hb
      obtain ⟨he, hone⟩ := Finset.mem_filter.1 he
      have h1 := hone a ha b hb
      rw [transfer, mul_assoc, inv_mul_eq_one] at h1
      obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 he
      obtain ⟨r, hr, hρ, -⟩ := hA₁ t ht
      have ha' := hρ (Finset.mem_image_of_mem ρ₁ (het ha))
      have := hσC ⟨r, hr, ha', ha', hρ (Finset.mem_image_of_mem ρ₁ (het hb))⟩
      show (ω₁ a).norm ≤ (ω₁ b).norm + C
      rw [h1]
      exact (FreeGroup.norm_mul_le _ _).trans (by omega)
  have hωt : ∀ x ∈ TriangleSurface.vertices T₁, (ωt x).norm ≤ n * C := fun x hx => by
    by_cases hxb : x ∈ TriangleSurface.vertices (boundary T₁)
    · rw [(hM.agree x hxb).2]
      exact hω₁ _ (vertices_boundary_subset (hM.bijOn.mapsTo hxb))
    · rw [(hM.old x hx hxb).2.2, FreeGroup.norm_one]
      exact Nat.zero_le _
  obtain ⟨T₂, ρ₂, ω₂, hS₂, hP₂, hA₂, hn₂, hU₂, hc₂, -, hB₂, hV₂, hk₂, hcar₂, hcard₂⟩ :=
    exists_short_cocycle hM.surface hM.placed hφ hM.anchored
      (ω := ωt) (L := 2 * (n * C) + (L + 1) * C) (fun e he x hx y hy => by
        obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 he
        obtain ⟨u, hu, hρ, -⟩ := hM.anchored t ht
        have hx' := hρ (Finset.mem_image_of_mem ρt (het hx))
        have h1 := hφC _ _ ⟨u, hu, hx', hx', hρ (Finset.mem_image_of_mem ρt (het hy))⟩
        have h2 := hωt x (TriangleSurface.mem_vertices.2 ⟨t, ht, het hx⟩)
        have h3 := hωt y (TriangleSurface.mem_vertices.2 ⟨t, ht, het hy⟩)
        refine (FreeGroup.norm_mul_le _ _).trans (le_trans (Nat.add_le_add_right
          (FreeGroup.norm_mul_le _ _) _) ?_)
        rw [FreeGroup.norm_inv_eq]
        omega)
      fun e he x hx y hy => by
        obtain ⟨e₀, he₀, hρe, -⟩ := hM.inside e he
        have hxb : x ∈ TriangleSurface.vertices (boundary T₁) :=
          TriangleSurface.mem_vertices.2 ⟨e, he, hx⟩
        have hyb : y ∈ TriangleSurface.vertices (boundary T₁) :=
          TriangleSurface.mem_vertices.2 ⟨e, he, hy⟩
        rw [transfer_pullbackValue_eq hσ hf hπb he₀ (hρe (Finset.mem_image_of_mem _ hx))
          (hρe (Finset.mem_image_of_mem _ hy)) (hM.agree x hxb) (hM.agree y hyb) hπ.self]
        rcases eq_or_ne x y with rfl | hne
        · rw [(hσ.transfer hA₁).self, FreeGroup.norm_one]
          exact Nat.zero_le _
        · have heq : e = {x, y} := (Finset.eq_of_subset_of_card_le
            (by simp [Finset.insert_subset_iff, hx, hy])
            (by rw [(TriangleSurface.mem_edges.1 (boundary_subset_edges he)).1,
              Finset.card_pair hne])).symm
          exact hnorm _ (boundary_subset_edges ((hM.edge x hxb y hyb).1 (heq ▸ he)))
            _ (by simp) _ (by simp)
  obtain ⟨S, ρ, ω, M, lab, hS, hP, hA, hU, hc, -, hVS, hdisj, hkeep, hMk, hzero, hmid, hbd, -,
    hcar, hcard⟩ := exists_midpoints hS₂ hP₂ hφ hA₂ hn₂
  refine ⟨T₂, ρ₂, ω₂, S, ρ, ω, M, lab, hP₂, hA₂, hB₂, fun x hx => hk₂ x
    (vertices_boundary_subset hx), hdisj, hVS, hkeep, hmid, hbd, hS, hc (hc₂ hM.connected), hP,
    hA, hU.trans (hU₂.trans hM.union), hMk, hzero, ?_, ?_, ?_⟩
  · refine hasFlatPotentials_of_loops hS hA (hcar (hcar₂ hM.carries)) hφ
      fun w a h₀ h₁ ha hch hone θ hθ => ?_
    obtain ⟨m, hm⟩ := exists_movesWithin_of_collapseValue (K := R) (free := free)
      (w := walkImage f π w) (a := f a)
      (by
        obtain ⟨q, rfl⟩ := exists_eq_cons h₀
        exact hπ.head?_walkImage a q)
      (by
        obtain ⟨q, rfl⟩ : ∃ q, w = q ++ [a] :=
          ⟨w.dropLast, (List.dropLast_append_getLast? a h₁).symm⟩
        exact hπ.getLast?_walkImage q a)
      (hπ.isChain_walkImage w hch) (by rw [← hσdef, walkProd_walkImage hπ hch]; exact hone)
    obtain ⟨k, hk⟩ := hnull w a h₀ h₁ ha hch ⟨m, hm⟩
    rw [hθ.walkProd_eq_of_movesWithin hk (fun x hx => by rwa [List.mem_singleton.1 hx])
      (List.isChain_singleton a), walkProd_singleton]
  · refine fun e he x hx y hy => ofAdd_anchorClass_add (φ := φ) hA (fun a b hab => ?_) he hx hy
    rw [hφdef, pullbackValue, if_pos hab]
    exact letterEnds_walkProd_collapseValue _ _ _ (hπ.ends a b).1 (hπ.ends a b).2
      (hπ.walk a b hab).1
  · refine hcard.trans (Nat.mul_le_mul_left _ (hcard₂.trans ?_))
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hM.card_le)

omit [NormedSpace ℝ W] [NormedAddCommGroup W] [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- A surface with a boundary matched to that of a lettered one is lettered. -/
theorem IsBoundaryMatch.isLetteredSurface {U : Type*} [DecidableEq U] {S : Finset (Finset V)}
    {M : Finset V} {ψ : V → V → FreeGroup (W × W)} {lab : V → W × W} {Lc : V → W → ZMod 2}
    {S' : Finset (Finset U)} {M' : Finset U} {ψ' : U → U → FreeGroup (W × W)}
    {lab' : U → W × W} {Lc' : U → W → ZMod 2} {g : V → U}
    (hh : IsBoundaryMatch S M ψ lab Lc S' M' ψ' lab' Lc' g)
    (hB : IsLetteredSurface S' M' ψ' lab' Lc') (hS : IsSurface S) (hc : IsConnected S)
    (hψ : IsCocycle S ψ) (hM : IsMarked S ψ M lab)
    (hzero : ∀ e ∈ edges S, ∀ x ∈ e, ∀ y ∈ e, x ∉ M → y ∉ M → ψ x y = 1)
    (hflat : HasFlatPotentials S ψ)
    (hclass : ∀ e ∈ edges S, ∀ x ∈ e, ∀ y ∈ e,
      Multiplicative.ofAdd (Lc x + Lc y) = letterEnds (ψ x y)) :
    IsLetteredSurface S M ψ lab Lc := by
  classical
  refine ⟨hS, hc, ?_, hψ, hM, hzero, hflat, hclass, fun w hw hwb => ?_, fun i => ?_⟩
  · obtain ⟨e, he⟩ := hB.boundary_nonempty
    obtain ⟨u, hu⟩ := Finset.card_pos.1
      (by rw [(TriangleSurface.mem_edges.1 (boundary_subset_edges he)).1]; omega : 0 < e.card)
    obtain ⟨x, hx, -⟩ := hh.bijOn.surjOn (TriangleSurface.mem_vertices.2 ⟨e, he, hu⟩)
    obtain ⟨d, hd, -⟩ := TriangleSurface.mem_vertices.1 hx
    exact ⟨d, hd⟩
  · rw [← hh.label w hwb hw]
    exact hB.distinct _ ((hh.mark w hwb).1 hw) (hh.bijOn.mapsTo hwb)
  · refine (Finset.card_le_card_of_injOn g (fun w hw => ?_) fun w hw w' hw' heq => ?_).trans
      (hB.two i)
    · obtain ⟨hwM, hwb, rfl⟩ := Finset.mem_filter.1 hw
      exact Finset.mem_filter.2
        ⟨(hh.mark w hwb).1 hwM, hh.bijOn.mapsTo hwb, hh.label w hwb hwM⟩
    · exact hh.bijOn.injOn (Finset.mem_filter.1 hw).2.1 (Finset.mem_filter.1 hw').2.1 heq

end Upper

end LowDimensionalTopology.Tower
