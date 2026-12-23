/-
When two tangle Jacobi diagrams present isomorphic graphs.
-/
import Canon.Jacobi.DiagramEquivalence
import Canon.Lemmas.Checks.JacobiDiagrams.SkeletonGraph

/-!
# Equivalent tangle Jacobi diagrams

Two tangle Jacobi diagrams are equivalent if an isomorphism of their graphs preserves the skeleton
and the cyclic orders of the half-edges off it.  For the graphs of two `Jacobi.TangleDiagram`s this
is `Jacobi.TangleDiagram.Equivalent`.

## Main results

* `Checks.SkeletonGraph.Graph.nonempty_iso_ofTangle_iff`: diagrams with isomorphic graphs.
-/

namespace Checks.SkeletonGraph.Graph

open Jacobi Jacobi.Diagram CyclicList

variable {S : Type} {circle : S → Bool}

/-- The points of the skeleton along a bijection of the legs. -/
def mapPoint {D E : TangleDiagram S} (g : D.L ≃ E.L) : Point circle D ≃ Point circle E :=
  Equiv.sumCongr g (Equiv.refl _)

/-- Lists of legs lie in the same way on a component exactly when the lists of its points are
rotations of each other. -/
theorem isRotated_iff_sameLegs {E : TangleDiagram S} {s : S} {a b : List E.L} (ha : a.Nodup) :
    (if h : circle s = false then (Sum.inr ⟨s, h⟩ : Point circle E) :: a.map Sum.inl
      else a.map Sum.inl).IsRotated (if h : circle s = false then
        Sum.inr ⟨s, h⟩ :: b.map Sum.inl else b.map Sum.inl) ↔
      (if circle s then SiteKind.circle else SiteKind.interval).SameLegs a b := by
  have hinj : Function.Injective (List.map (Sum.inl : E.L → Point circle E)) :=
    List.map_injective_iff.2 Sum.inl_injective
  by_cases hc : circle s = false
  · rw [dif_pos hc, dif_pos hc, if_neg (hc.trans_ne Bool.false_ne_true)]
    refine ⟨fun h => hinj (eq_of_isRotated_cons ?_ h), fun h => ?_⟩
    · exact List.nodup_cons.2 ⟨by simp, ha.map Sum.inl_injective⟩
    · rw [show a = b from h]
  · rw [dif_neg hc, dif_neg hc, if_pos (by simpa using hc)]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, hinj (by rw [List.map_rotate, hn])⟩
    · exact fun h => h.map _

/-- A bijection of the legs respects the order along the skeleton exactly when it carries the lists
of the first diagram to those of the second, up to rotation on circles. -/
theorem succ_mapPoint_iff {D E : TangleDiagram S} (g : D.L ≃ E.L) :
    (∀ p : Point circle D, succ circle E (mapPoint g p) = mapPoint g (succ circle D p) ∧
        pointSite circle E (mapPoint g p) = pointSite circle D p) ↔
      ∀ s, (if circle s then SiteKind.circle else SiteKind.interval).SameLegs (E.legs s)
        ((D.legs s).map g) := by
  classical
  have hring : ∀ s, (ring circle D s).map (mapPoint g) = if h : circle s = false then
      Sum.inr ⟨s, h⟩ :: ((D.legs s).map g).map Sum.inl else ((D.legs s).map g).map Sum.inl := by
    intro s
    unfold ring
    split <;> simp [mapPoint, Function.comp_def]
  have hiff : ∀ s, (ring circle E s).IsRotated ((ring circle D s).map (mapPoint g)) ↔
      (if circle s then SiteKind.circle else SiteKind.interval).SameLegs (E.legs s)
        ((D.legs s).map g) := by
    intro s
    rw [hring]
    exact isRotated_iff_sameLegs (E.legs_nodup s)
  constructor
  · intro h s
    have hmem : ∀ p, p ∈ ring circle E s ↔ p ∈ (ring circle D s).map (mapPoint g) := by
      intro p
      obtain ⟨p, rfl⟩ := (mapPoint g).surjective p
      rw [List.mem_map_of_injective (mapPoint g).injective, mem_ring, mem_ring, (h p).2]
    refine (hiff s).1 (isRotated_of_formPerm_eq (ring_nodup circle E s)
      ((ring_nodup circle D s).map (mapPoint g).injective) hmem fun p hp => ?_)
    obtain ⟨p, hp', rfl⟩ := List.mem_map.1 ((hmem p).1 hp)
    rw [formPerm_map_apply (mapPoint g).injective (ring_nodup circle D s) hp',
      ← succ_apply ((mem_ring circle).1 hp), ← succ_apply ((mem_ring circle).1 hp')]
    exact (h p).1
  · intro h p
    have hp : p ∈ ring circle D (pointSite circle D p) := (mem_ring circle).2 rfl
    have hrot := (hiff (pointSite circle D p)).2 (h _)
    have hs : pointSite circle E (mapPoint g p) = pointSite circle D p :=
      (mem_ring circle).1 (hrot.mem_iff.2 (List.mem_map_of_mem hp))
    refine ⟨?_, hs⟩
    rw [succ_apply hs, List.formPerm_eq_of_isRotated (ring_nodup circle E _) hrot,
      formPerm_map_apply (mapPoint g).injective (ring_nodup circle D _) hp, ← succ_apply rfl]

/-- A bijection between two sums that respects the first summand in both directions is a sum of two
bijections on the first summands. -/
theorem exists_inl_equiv {α β γ δ : Type*} (e : α ⊕ β ≃ γ ⊕ δ)
    (h : ∀ a, ∃ c, e (Sum.inl a) = Sum.inl c) (h' : ∀ c, ∃ a, e (Sum.inl a) = Sum.inl c) :
    ∃ e₁ : α ≃ γ, ∀ a, e (Sum.inl a) = Sum.inl (e₁ a) := by
  choose f hf using h
  refine ⟨Equiv.ofBijective f ⟨fun a b hab => ?_, fun c => ?_⟩, hf⟩
  · exact Sum.inl_injective (e.injective ((hf a).trans (hab ▸ (hf b).symm)))
  · obtain ⟨a, ha⟩ := h' c
    exact ⟨a, Sum.inl_injective ((hf a).symm.trans ha)⟩

/-- Two diagrams on the same skeleton present isomorphic graphs exactly when they are equivalent. -/
theorem nonempty_iso_ofTangle_iff [Finite S] (D E : TangleDiagram S) :
    Nonempty ((ofTangle circle D).Iso (ofTangle circle E)) ↔
      TangleDiagram.Equivalent circle D E := by
  constructor
  · rintro ⟨ν, η, hν, hmate, hside, hturn⟩
    change TangleVertex circle D ≃ TangleVertex circle E at ν
    change TangleHalf circle D ≃ TangleHalf circle E at η
    change ∀ x, tangleVertex circle E (η x) = ν (tangleVertex circle D x) at hν
    change ∀ x, tangleMate circle E (η x) = η (tangleMate circle D x) at hmate
    change ∀ x, tangleSide circle E (η x) = tangleSide circle D x at hside
    change ∀ x, Equiv.sumCongr UniTrivalentGraph.rotate (Equiv.refl _) (η x) =
      η (Equiv.sumCongr UniTrivalentGraph.rotate (Equiv.refl _) x) at hturn
    have hoff : ∀ x, (∃ y, η x = Sum.inl y) ↔ ∃ y, x = Sum.inl y := by
      intro x
      have h := hside x
      rcases x with x | ⟨p, b⟩ <;> rcases hx : η _ with y | ⟨q, c⟩ <;> simp [hx, tangleSide] at h ⊢
    obtain ⟨η₀, hη₀⟩ := exists_inl_equiv η (fun x => (hoff _).2 ⟨x, rfl⟩) fun y => by
      obtain ⟨x, hx⟩ := η.surjective (Sum.inl y)
      obtain ⟨x, rfl⟩ := (hoff x).1 ⟨y, hx⟩
      exact ⟨x, hx⟩
    have hνη : ∀ x, ν (Sum.inl (vertexOf x)) = Sum.inl (vertexOf (η₀ x)) := fun x =>
      (hν (Sum.inl x)).symm.trans (congrArg (tangleVertex circle E) (hη₀ x))
    have hend : ∀ {V L : Type} (n : V ⊕ L), ∃ x : HalfEdge V L, vertexOf x = n := by
      rintro V L (v | l)
      · exact ⟨Sum.inl (v, 0), rfl⟩
      · exact ⟨Sum.inr l, rfl⟩
    obtain ⟨ν₀, hν₀⟩ := exists_inl_equiv ν (fun n => by
        obtain ⟨x, rfl⟩ := hend n
        exact ⟨_, hνη x⟩) fun n => by
      obtain ⟨y, rfl⟩ := hend n
      obtain ⟨x, rfl⟩ := η₀.surjective y
      exact ⟨_, hνη x⟩
    obtain ⟨f, g, r, hfgr⟩ := UniTrivalentGraph.exists_eq_map_of_rotate (ν := ν₀) (η := η₀)
      (fun x => Sum.inl_injective ((hνη x).symm.trans (hν₀ _))) fun x => by
        have h := hturn (Sum.inl x)
        rw [hη₀] at h
        exact Sum.inl_injective (h.trans (hη₀ (UniTrivalentGraph.rotate x)))
    have hleg : ∀ l b, η (Sum.inr (Sum.inl l, b)) = Sum.inr (Sum.inl (g l), b) := by
      intro l b
      have hv := hν (Sum.inr (Sum.inl l, b))
      have hs := hside (Sum.inr (Sum.inl l, b))
      change _ = ν (Sum.inl (Sum.inr l)) at hv
      rw [show ν (Sum.inl (Sum.inr l)) = Sum.inl (Sum.inr (g l)) from
        (hνη (Sum.inr l)).trans (by rw [hfgr]; rfl)] at hv
      rcases hx : η (Sum.inr (Sum.inl l, b)) with y | ⟨m | t, c⟩ <;> rw [hx] at hv hs
      · cases hs
      · obtain rfl : m = g l := Sum.inr_injective (Sum.inl_injective hv)
        rw [(Prod.mk.inj (Option.some.inj hs)).2]
      · cases hv
    have hpoint : ∀ p b, η (Sum.inr (p, b)) = Sum.inr (mapPoint g p, b) := by
      rintro (l | t) b
      · exact hleg l b
      · have hs := hside (Sum.inr (Sum.inr t, b))
        rcases hx : η (Sum.inr (Sum.inr t, b)) with y | ⟨m | t', c⟩
        · rw [hx] at hs
          cases hs
        · obtain ⟨l, rfl⟩ := g.surjective m
          have := η.injective (hx.trans (hleg l c).symm)
          cases this
        · rw [hx] at hs
          obtain ⟨h1, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
          rw [(Subtype.ext h1 : t' = t)]
          rfl
    refine ⟨f, g, r, fun x => ?_, (succ_mapPoint_iff g).1 fun p => ⟨?_, ?_⟩⟩
    · have h := hmate (Sum.inl x)
      rw [hη₀] at h
      rw [← hfgr, ← hfgr]
      exact Sum.inl_injective (h.trans (hη₀ _))
    · have h := hmate (Sum.inr (p, true))
      rw [hpoint] at h
      exact congrArg Prod.fst (Sum.inr_injective (h.trans (hpoint _ false)))
    · have h := hside (Sum.inr (p, true))
      rw [hpoint] at h
      exact congrArg Prod.fst (Option.some.inj h)
  · rintro ⟨f, g, r, hfgr, hlegs⟩
    have hp := (succ_mapPoint_iff (circle := circle) g).2 hlegs
    refine ⟨⟨Equiv.sumCongr (Equiv.sumCongr f g) (Equiv.refl _), Equiv.sumCongr
      (Equiv.sumCongr (Equiv.prodShear f fun v => Equiv.addRight (r v)) g)
      (Equiv.prodCongr (mapPoint g) (Equiv.refl _)), ?_, ?_, ?_, ?_⟩⟩
    · rintro ((⟨v, j⟩ | l) | ⟨l | t, b⟩) <;> rfl
    · have hx : ∀ x : HalfEdge D.V D.L, Sum.map (fun p : D.V × Fin 3 => (f p.1, p.2 + r p.1)) g x =
          Equiv.sumCongr (Equiv.prodShear f fun v => Equiv.addRight (r v)) g x := by
        rintro (⟨v, j⟩ | l) <;> rfl
      rintro (x | ⟨p, _ | _⟩)
      · have h := hfgr x
        rw [hx, hx] at h
        exact congrArg Sum.inl h
      · refine congrArg (fun q => Sum.inr (q, true)) ((Equiv.symm_apply_eq _).2 ?_)
        have h := (hp ((succ circle D).symm p)).1
        rw [Equiv.apply_symm_apply] at h
        exact h.symm
      · exact congrArg (fun q => Sum.inr (q, false)) (hp p).1
    · rintro (x | ⟨p, b⟩)
      · rfl
      · exact congrArg (fun s => some (s, b)) (hp p).2
    · rintro ((⟨v, j⟩ | l) | x)
      · exact congrArg (fun i => Sum.inl (Sum.inl (f v, i))) (add_right_comm j (r v) 1)
      · rfl
      · rfl

end Checks.SkeletonGraph.Graph
