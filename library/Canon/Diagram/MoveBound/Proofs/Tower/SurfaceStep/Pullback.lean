/-
Values and potentials pulled back along a map given by walks.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.CutPotential
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Words
import Canon.Lemmas.LowDimensionalTopology.Tower.LoopMap

/-!
# Pullbacks along walks

A cocycle of the target pulls back along a map given by walks.  If a closed walk with trivial
value has trivial value for every cocycle mod 2, then a refinement that carries these cocycles
has potentials mod 2 on its edges without letter.  The classes of the anchors, changed by the
ends of the offsets, change by the ends of the values.

## Main definitions

* `LowDimensionalTopology.Tower.pullbackValue`: the value of an edge pulled back.
* `LowDimensionalTopology.Tower.anchorClass`: the class of a refined vertex.

## Main results

* `LowDimensionalTopology.Tower.isCocycle_pullbackValue`, `LowDimensionalTopology.Tower.walkProd_walkImage`.
* `LowDimensionalTopology.Tower.hasFlatPotentials_of_loops`: **potentials from null loops**.
* `LowDimensionalTopology.Tower.ofAdd_anchorClass_add`: **the changes of the classes**.
* `LowDimensionalTopology.Tower.transfer_pullbackValue_eq`: the values over the boundary.
-/

open Finset Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {α β G : Type*} [Group G]

/-- The product over a walk backwards is inverse. -/
theorem walkProd_reverse (σ : α → α → G) (hinv : ∀ x y, σ y x = (σ x y)⁻¹) :
    ∀ w : List α, walkProd σ w.reverse = (walkProd σ w)⁻¹
  | [] => by simp [walkProd]
  | [a] => by simp [walkProd_singleton]
  | a :: b :: w => by
    rw [List.reverse_cons, walkProd_join σ [a] (x := b) (by simp),
      walkProd_reverse σ hinv (b :: w), walkProd_cons_cons, walkProd_cons_cons,
      walkProd_singleton, mul_one, hinv a b, mul_inv_rev]

variable [DecidableEq α] {T : Finset (Finset α)}

omit [DecidableEq α] in
/-- The members of a chain of edges are vertices. -/
theorem triangleFill_of_mem {w : List α} {a : α} (h₀ : w.head? = some a)
    (ha : triangleFill T a a a) (hc : w.IsChain fun x y => triangleFill T x x y) :
    ∀ x ∈ w, triangleFill T x x x := by
  induction w generalizing a with
  | nil => simp
  | cons z w ih =>
    obtain rfl : z = a := by simpa using h₀
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha
    cases w with
    | nil => simp at hx
    | cons y w =>
      obtain ⟨⟨s, hs, -, -, hy⟩, hc'⟩ := List.isChain_cons_cons.1 hc
      exact ih rfl ⟨s, hs, hy, hy, hy⟩ hc' x hx

omit [DecidableEq α] in
/-- The value of a walk is kept by moves. -/
theorem IsCocycle.walkProd_eq_of_movesWithin {φ : α → α → G} (hφ : IsCocycle T φ) {w w' : List α}
    {n : ℕ} (h : MovesWithin (triangleFill T) n w w') (hw : ∀ x ∈ w', triangleFill T x x x)
    (hc : w'.IsChain fun x y => triangleFill T x x y) : walkProd φ w = walkProd φ w' := by
  have hσ : ∀ x y z, triangleFill T x y z → φ x y * φ y z = φ x z :=
    fun x y z ⟨s, hs, hx, hy, hz⟩ => hφ.mul s hs x hx y hy z hz
  suffices ∀ {m : ℕ} {u v : List α}, MovesWithin (triangleFill T) m u v →
      (∀ x ∈ v, triangleFill T x x x) ∧ v.IsChain (fun x y => triangleFill T x x y) →
      ((∀ x ∈ u, triangleFill T x x x) ∧ u.IsChain (fun x y => triangleFill T x x y)) ∧
        walkProd φ u = walkProd φ v from (this h ⟨hw, hc⟩).2
  intro m u v hm hv
  induction hm with
  | refl => exact ⟨hv, rfl⟩
  | head hs _ ih =>
    obtain ⟨hu, he⟩ := ih hv
    rcases hs with hs | hs
    · obtain ⟨hiff, heq⟩ := walkProd_of_move (isFaceRel_triangleFill T) hσ (fun x _ => hφ.self x) hs
      exact ⟨hiff.2 hu, (heq hu.1).trans he⟩
    · obtain ⟨hiff, heq⟩ := walkProd_of_move (isFaceRel_triangleFill T) hσ (fun x _ => hφ.self x) hs
      exact ⟨hiff.1 hu, (heq (hiff.1 hu).1).symm.trans he⟩

section Pullback

variable [DecidableEq β] {R : Finset (Finset β)} {σ : β → β → G} {f : α → β}
  {π : α → α → List β} {L A : ℕ}

open scoped Classical in
/-- The value of an edge pulled back along walks. -/
def pullbackValue (T : Finset (Finset α)) (σ : β → β → G) (π : α → α → List β) (a b : α) : G :=
  if triangleFill T a a b then walkProd σ (π a b) else 1

omit [DecidableEq β] in
/-- The vertices go to vertices, when one does. -/
theorem triangleFill_map (hT : IsConnected T)
    (h : IsWalkMap (triangleFill T) (triangleFill R) L A f π) {v : α} (hv : v ∈ vertices T)
    (hfv : triangleFill R (f v) (f v) (f v)) {a : α} (ha : a ∈ vertices T) :
    triangleFill R (f a) (f a) (f a) := by
  refine vertex_induction hT (P := fun u => triangleFill R (f u) (f u) (f u))
    (fun e he x hx y hy hP => ?_) hv hfv ha
  obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 he
  exact triangleFill_of_mem (h.ends x y).1 hP (h.walk x y ⟨t, ht, het hx, het hx, het hy⟩).1 _
    (List.mem_of_getLast? (h.ends x y).2)

/-- The vertices go to vertices, when the boundary goes onto a boundary. -/
theorem triangleFill_map_of_boundary (hT : IsConnected T)
    (hw : IsWalkMap (triangleFill T) (triangleFill R) L A f π) {h : α → β}
    (hbij : Set.BijOn h (vertices (boundary T)) (vertices (boundary R)))
    (hTb : (boundary T).Nonempty) (hf : ∀ x ∈ vertices (boundary T), f x = h x) {a : α}
    (ha : a ∈ vertices T) : triangleFill R (f a) (f a) (f a) := by
  obtain ⟨e, he⟩ := hTb
  obtain ⟨x, hx⟩ := Finset.card_pos.1
    (by rw [(TriangleSurface.mem_edges.1 (boundary_subset_edges he)).1]; omega : 0 < e.card)
  have hxb : x ∈ vertices (boundary T) := TriangleSurface.mem_vertices.2 ⟨e, he, hx⟩
  obtain ⟨r, hr, hxr⟩ :=
    TriangleSurface.mem_vertices.1 (vertices_boundary_subset (hbij.mapsTo hxb))
  rw [← hf x hxb] at hxr
  exact triangleFill_map hT hw (vertices_boundary_subset hxb) ⟨r, hr, hxr, hxr, hxr⟩ ha

omit [DecidableEq β] in
/-- **The pullback is a cocycle.** -/
theorem isCocycle_pullbackValue (hσ : IsCocycle R σ)
    (h : IsWalkMap (triangleFill T) (triangleFill R) L A f π)
    (hf : ∀ a ∈ vertices T, triangleFill R (f a) (f a) (f a)) :
    IsCocycle T (pullbackValue T σ π) := by
  classical
  have hmul : ∀ a b c, triangleFill T a b c →
      walkProd σ (π a b) * walkProd σ (π b c) = walkProd σ (π a c) := by
    intro a b c hG
    obtain ⟨s, hs, ha, hb, hc⟩ := hG
    obtain ⟨q, hq⟩ := exists_eq_cons (h.ends b c).1
    rw [← hσ.walkProd_eq_of_movesWithin (h.face a b c ⟨s, hs, ha, hb, hc⟩)
      (triangleFill_of_mem (h.ends a c).1 (hf a (TriangleSurface.mem_vertices.2 ⟨s, hs, ha⟩))
        (h.walk a c ⟨s, hs, ha, ha, hc⟩).1) (h.walk a c ⟨s, hs, ha, ha, hc⟩).1, hq, List.tail_cons,
      walkProd_join σ _ (h.ends a b).2]
  have hone : ∀ a, walkProd σ (π a a) = 1 := fun a => by rw [h.self, walkProd_singleton]
  refine ⟨fun a => ?_, fun a b => ?_, fun t ht x hx y hy z hz => ?_⟩
  · rw [pullbackValue]
    split_ifs
    exacts [hone a, rfl]
  · have hiff : triangleFill T b b a ↔ triangleFill T a a b :=
      ⟨fun ⟨s, hs, hb, _, ha⟩ => ⟨s, hs, ha, ha, hb⟩, fun ⟨s, hs, ha, _, hb⟩ => ⟨s, hs, hb, hb, ha⟩⟩
    simp only [pullbackValue, hiff]
    split_ifs with hab
    · obtain ⟨s, hs, ha, -, hb⟩ := hab
      have := hmul a b a ⟨s, hs, ha, hb, ha⟩
      rw [hone] at this
      exact eq_inv_of_mul_eq_one_right this
    · exact inv_one.symm
  · simp only [pullbackValue, if_pos (show triangleFill T x x y from ⟨t, ht, hx, hx, hy⟩),
      if_pos (show triangleFill T y y z from ⟨t, ht, hy, hy, hz⟩),
      if_pos (show triangleFill T x x z from ⟨t, ht, hx, hx, hz⟩)]
    exact hmul x y z ⟨t, ht, hx, hy, hz⟩

omit [DecidableEq α] [DecidableEq β] in
/-- The value of the image of a walk is the pulled back value. -/
theorem walkProd_walkImage (h : IsWalkMap (triangleFill T) (triangleFill R) L A f π) :
    ∀ {w : List α}, w.IsChain (fun x y => triangleFill T x x y) →
      walkProd σ (walkImage f π w) = walkProd (pullbackValue T σ π) w
  | [], _ => rfl
  | [a], _ => by simp [walkImage, walkProd_singleton]
  | a :: b :: w, hc => by
    classical
    obtain ⟨hab, hc'⟩ := List.isChain_cons_cons.1 hc
    obtain ⟨t, ht⟩ := exists_eq_cons (h.head?_walkImage b w)
    rw [walkImage, ht, List.tail_cons, walkProd_join σ _ (h.ends a b).2, ← ht,
      walkProd_walkImage h hc', walkProd_cons_cons, pullbackValue, if_pos hab]

end Pullback

section Closed

omit [DecidableEq α] in
/-- Values that are trivial round every closed walk have a potential. -/
theorem exists_potential_of_closed (r : α → α → Prop) (hr : ∀ x y, r x y → r y x)
    (σ : α → α → G) (hinv : ∀ x y, σ y x = (σ x y)⁻¹)
    (hclosed : ∀ (w : List α) (a : α), w.head? = some a → w.getLast? = some a → w.IsChain r →
      walkProd σ w = 1) :
    ∃ P : α → G, ∀ x y, r x y → σ x y = (P x)⁻¹ * P y := by
  have hsymm : ∀ {x y}, Relation.ReflTransGen r x y → Relation.ReflTransGen r y x := fun h => by
    induction h with
    | refl => exact .refl
    | tail _ hxy ih => exact ih.head (hr _ _ hxy)
  let s : Setoid α := ⟨Relation.ReflTransGen r, fun _ => .refl, hsymm, .trans⟩
  have hwalk : ∀ x, ∃ w : List α, w.head? = some (Quotient.mk s x).out ∧
      w.getLast? = some x ∧ w.IsChain r := fun x => by
    have h : Relation.ReflTransGen r (Quotient.mk s x).out x :=
      Quotient.exact (Quotient.out_eq (Quotient.mk s x))
    generalize (Quotient.mk s x).out = o at h
    induction h with
    | refl => exact ⟨[o], rfl, rfl, List.isChain_singleton o⟩
    | @tail b c _ hbc ih =>
      obtain ⟨w, h₀, h₁, hc⟩ := ih
      refine ⟨w ++ [c], by rw [List.head?_append, h₀]; rfl, by simp,
        hc.append (List.isChain_singleton c) fun u hu v hv => ?_⟩
      rw [h₁, Option.mem_def, Option.some.injEq] at hu
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hv
      exact hu ▸ hv ▸ hbc
  choose w h₀ h₁ hc using hwalk
  refine ⟨fun x => walkProd σ (w x), fun x y hxy => ?_⟩
  have hout : (Quotient.mk s x).out = (Quotient.mk s y).out :=
    congrArg Quotient.out (Quotient.sound (Relation.ReflTransGen.single hxy))
  have hsym : ∀ a b, r a b → flip r a b := fun a b h => hr a b h
  have hh := hclosed (w x ++ (w y).reverse) (Quotient.mk s x).out
    (by rw [List.head?_append, h₀]; rfl)
    (by rw [List.getLast?_append, List.getLast?_reverse, h₀ y, hout]; rfl)
    ((hc x).append (List.isChain_reverse.2 ((hc y).imp hsym)) fun u hu v hv => by
      rw [h₁, Option.mem_def, Option.some.injEq] at hu
      rw [List.head?_reverse, h₁, Option.mem_def, Option.some.injEq] at hv
      exact hu ▸ hv ▸ hxy)
  obtain ⟨q, hq⟩ := exists_eq_cons (a := y) (w := (w y).reverse) (by rw [List.head?_reverse, h₁])
  rw [walkProd_join σ _ (h₁ x), hq, walkProd_cons_cons, ← hq, walkProd_reverse σ hinv] at hh
  have key : σ x y = (walkProd σ (w x))⁻¹ * walkProd σ (w y) := by
    rw [eq_inv_mul_iff_mul_eq]
    rw [← mul_assoc, mul_inv_eq_one] at hh
    exact hh
  exact key

end Closed

section Flat

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V] {T₀ S : Finset (Finset V)}
  {φ : V → V → G} {ρ : V → V} {ω : V → G}

omit [AddCommGroup V] [Module ℝ V] [DecidableEq V] in
/-- The value of a walk of refined vertices. -/
theorem walkProd_transfer : ∀ {w : List V} {x y : V}, w.head? = some x → w.getLast? = some y →
    walkProd (transfer φ ρ ω) w = (ω x)⁻¹ * walkProd φ (w.map ρ) * ω y
  | [], _, _, h, _ => by simp at h
  | [a], x, y, hx, hy => by
    obtain rfl : a = x := by simpa using hx
    obtain rfl : a = y := by simpa using hy
    simp [walkProd_singleton]
  | a :: b :: w, x, y, hx, hy => by
    obtain rfl : a = x := by simpa using hx
    rw [walkProd_cons_cons, walkProd_transfer (w := b :: w) (x := b) (y := y) rfl
      (by simpa [List.getLast?_cons_cons] using hy), List.map_cons, List.map_cons, List.map_cons,
      walkProd_cons_cons, transfer]
    group

/-- **Potentials from null loops.**  If the value of every closed walk with trivial value is trivial
for every cocycle mod 2, a refinement that carries these has potentials mod 2 on the edges without
letter. -/
theorem hasFlatPotentials_of_loops {κ : Type*} {φ : V → V → FreeGroup κ} {ω : V → FreeGroup κ}
    (hS : IsSurface S) (hA : IsAnchored T₀ S ρ) (hC : CarriesCocycles T₀ S ρ)
    (hφ : IsCocycle T₀ φ)
    (hloop : ∀ (w : List V) (a : V), w.head? = some a → w.getLast? = some a →
      triangleFill T₀ a a a → w.IsChain (fun x y => triangleFill T₀ x x y) → walkProd φ w = 1 →
      ∀ θ : V → V → Multiplicative (ZMod 2), IsCocycle T₀ θ → walkProd θ w = 1) :
    HasFlatPotentials S (transfer φ ρ ω) := by
  classical
  intro c hc
  set ψ := transfer φ ρ ω
  have hψ : IsCocycle S ψ := hφ.transfer hA
  let θ : V → V → Multiplicative (ZMod 2) := fun x y =>
    Multiplicative.ofAdd (if x = y then 0 else c {x, y})
  have hθ : IsCocycle S θ := by
    refine .of_triangle (fun x => by simp [θ]) (fun x y => ?_) fun t ht => ?_
    · simp only [θ, eq_comm (a := y), Finset.pair_comm y x, ← ofAdd_neg, ZModModule.neg_eq_self]
    · obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.1 (hS.card_eq t ht)
      have h := hc _ ht
      rw [sum_powersetCard_two hab had hbd, ← add_assoc, add_right_comm,
        CharTwo.add_eq_zero] at h
      exact ⟨a, b, d, rfl, by simp [θ, hab, had, hbd, ← ofAdd_add, h]⟩
  obtain ⟨φ₂, hφ₂, ω₂, hθeq⟩ := hC θ hθ
  let r : V → V → Prop := fun x y => ({x, y} : Finset V) ∈ edges S ∧ ψ x y = 1
  obtain ⟨P, hP⟩ := exists_potential_of_closed r
    (fun x y h => ⟨Finset.pair_comm x y ▸ h.1, by rw [hψ.inv, h.2, inv_one]⟩) θ hθ.inv
    fun w a h₀ h₁ hw => by
      rcases w with - | ⟨z, w⟩
      · simp at h₀
      obtain rfl : z = a := by simpa using h₀
      rcases w with - | ⟨b, w⟩
      · exact walkProd_singleton _ _
      have hone : walkProd ψ (z :: b :: w) = 1 := by
        clear h₀ h₁
        induction w generalizing z b with
        | nil =>
          rw [walkProd_cons_cons, walkProd_singleton, mul_one]
          exact (List.isChain_cons_cons.1 hw).1.2
        | cons d w ih =>
          obtain ⟨hzb, hw'⟩ := List.isChain_cons_cons.1 hw
          rw [walkProd_cons_cons, hzb.2, one_mul]
          exact ih b d hw'
      rw [walkProd_transfer rfl h₁, mul_assoc, inv_mul_eq_one] at hone
      have hbase : triangleFill T₀ (ρ z) (ρ z) (ρ z) := by
        obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 (List.isChain_cons_cons.1 hw).1.1
        obtain ⟨u, hu, hρ, -⟩ := hA t ht
        have := hρ (Finset.mem_image_of_mem ρ (het (Finset.mem_insert_self z {b})))
        exact ⟨u, hu, this, this, this⟩
      have hchain : ((z :: b :: w).map ρ).IsChain fun x y => triangleFill T₀ x x y :=
        List.isChain_map_of_isChain ρ (fun p q hpq => by
          obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 hpq.1
          obtain ⟨u, hu, hρ, -⟩ := hA t ht
          have hp := hρ (Finset.mem_image_of_mem ρ (het (Finset.mem_insert_self p {q})))
          exact ⟨u, hu, hp, hp, hρ (Finset.mem_image_of_mem ρ (het (by simp)))⟩) hw
      have h2 := hloop _ (ρ z) rfl (by rw [List.getLast?_map, h₁]; rfl) hbase hchain
        (mul_eq_right.1 hone.symm) φ₂ hφ₂
      have htr : walkProd θ (z :: b :: w) = walkProd (transfer φ₂ ρ ω₂) (z :: b :: w) := by
        clear h₀ h₁ hone hchain h2 hbase
        induction w generalizing z b with
        | nil =>
          simp only [walkProd_cons_cons, walkProd_singleton]
          rw [hθeq _ (List.isChain_cons_cons.1 hw).1.1 z (by simp) b (by simp)]
        | cons d w ih =>
          obtain ⟨hzb, hw'⟩ := List.isChain_cons_cons.1 hw
          rw [walkProd_cons_cons, walkProd_cons_cons (transfer φ₂ ρ ω₂),
            hθeq _ hzb.1 z (by simp) b (by simp), ih b d hw']
      rw [htr, walkProd_transfer rfl h₁, h2, mul_one, inv_mul_cancel]
  refine ⟨fun x => Multiplicative.toAdd (P x), fun e he h1 => ?_⟩
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 (TriangleSurface.mem_edges.1 he).1
  have h := congrArg Multiplicative.toAdd (hP x y ⟨he, h1 x (by simp) y (by simp)⟩)
  simp only [θ, toAdd_ofAdd, if_neg hxy, toAdd_mul, toAdd_inv, ZModModule.neg_eq_self] at h
  rw [Finset.sum_pair hxy, h]

end Flat

section Classes

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V] [LinearOrder W]
  {T₀ S : Finset (Finset V)}

/-- The class of a refined vertex: that of the image of its anchor, changed by its offset. -/
def anchorClass (f : V → W) (ρ : V → V) (ω : V → FreeGroup (W × W)) (x : V) : W → ZMod 2 :=
  Pi.single (f (ρ x)) 1 + Multiplicative.toAdd (letterEnds (ω x))

/-- **The changes of the classes** along the edges are the ends of the values. -/
theorem ofAdd_anchorClass_add {φ : V → V → FreeGroup (W × W)} {f : V → W} {ρ : V → V}
    {ω : V → FreeGroup (W × W)} (hA : IsAnchored T₀ S ρ)
    (hφ : ∀ a b, triangleFill T₀ a a b →
      letterEnds (φ a b) = Multiplicative.ofAdd (Pi.single (f a) 1 + Pi.single (f b) 1))
    {e : Finset V} (he : e ∈ edges S) {x y : V} (hx : x ∈ e) (hy : y ∈ e) :
    Multiplicative.ofAdd (anchorClass f ρ ω x + anchorClass f ρ ω y) =
      letterEnds (transfer φ ρ ω x y) := by
  obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 he
  obtain ⟨u, hu, hρ, -⟩ := hA t ht
  have hfill : triangleFill T₀ (ρ x) (ρ x) (ρ y) :=
    ⟨u, hu, hρ (Finset.mem_image_of_mem ρ (het hx)), hρ (Finset.mem_image_of_mem ρ (het hx)),
      hρ (Finset.mem_image_of_mem ρ (het hy))⟩
  rw [transfer, map_mul, map_mul, map_inv, hφ _ _ hfill]
  simp only [anchorClass]
  generalize (Pi.single (f (ρ x)) 1 : W → ZMod 2) = p,
    (Pi.single (f (ρ y)) 1 : W → ZMod 2) = q
  rw [← ofAdd_toAdd (letterEnds (ω x)), ← ofAdd_toAdd (letterEnds (ω y)), ← ofAdd_neg,
    ← ofAdd_add, ← ofAdd_add, ZModModule.neg_eq_self]
  congr 1
  simp only [toAdd_ofAdd]
  abel

end Classes

section Mirrored

variable {V W : Type*} [DecidableEq V] {T : Finset (Finset V)}
  {R : Finset (Finset W)} {σ : W → W → G} {h f : V → W} {π : V → V → List W}

/-- Over a boundary edge the values pulled back are the values of the images. -/
theorem transfer_pullbackValue_eq (hσ : IsCocycle R σ)
    (hf : ∀ x ∈ TriangleSurface.vertices (boundary T), f x = h x)
    (hπb : ∀ e ∈ boundary T, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → π x y = [h x, h y]) {e : Finset V}
    (he : e ∈ boundary T) {ρ : V → V} {ω : V → G} {ρ' : W → W} {ω' : W → G} {x y : V} {u v : W}
    (hxe : ρ x ∈ e) (hye : ρ y ∈ e) (hx : f (ρ x) = ρ' u ∧ ω x = ω' u)
    (hy : f (ρ y) = ρ' v ∧ ω y = ω' v) (hself : ∀ a, π a a = [f a]) :
    transfer (pullbackValue T σ π) ρ ω x y = transfer σ ρ' ω' u v := by
  have hvert : ∀ z ∈ e, f z = h z := fun z hz =>
    hf z (TriangleSurface.mem_vertices.2 ⟨e, he, hz⟩)
  obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges he)
  simp only [transfer, pullbackValue,
    if_pos (show triangleFill T (ρ x) (ρ x) (ρ y) from ⟨t, ht, het hxe, het hxe, het hye⟩),
    hx.2, hy.2, ← hx.1, ← hy.1]
  rcases eq_or_ne (ρ x) (ρ y) with heq | hne
  · rw [heq, hself, walkProd_singleton, hσ.self]
  · rw [hπb e he _ hxe _ hye hne, walkProd_cons_cons, walkProd_singleton, mul_one,
      hvert _ hxe, hvert _ hye]

end Mirrored

end LowDimensionalTopology.Tower
