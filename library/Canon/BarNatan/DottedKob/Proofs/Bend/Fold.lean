/-
Cobordisms bent to cobordisms from the empty smoothing.
-/
import Canon.Lemmas.BarNatan.Bend.Cap
import Canon.Lemmas.BarNatan.Bend.Circles
import Canon.Lemmas.BarNatan.DottedSpan
import Canon.Lemmas.BarNatan.Surf
import Canon.Models.FurtherTheory.CobordismDual.Reflect

/-!
# Bending a cobordism

A cobordism from `B` to `A` is bent to a cobordism from the empty smoothing to the closed curves of
`A` joined to the mirror image of `B` (`BarNatan.ArcDiagram.bend`).
-/

/-- Two functions that take equal values at the same pairs of points of a set have equally many
values on it. -/
theorem Finset.card_image_eq_card_image {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ x ∈ s, ∀ y ∈ s, f x = f y ↔ g x = g y) : (s.image f).card = (s.image g).card := by
  have h1 : s.image f = (s.image fun x => (f x, g x)).image Prod.fst := by
    rw [Finset.image_image]
    rfl
  have h2 : s.image g = (s.image fun x => (f x, g x)).image Prod.snd := by
    rw [Finset.image_image]
    rfl
  rw [h1, h2]
  refine (Finset.card_image_of_injOn ?_).trans (Finset.card_image_of_injOn ?_).symm
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    exact Prod.ext hab ((h x hx y hy).1 hab)
  · intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    exact Prod.ext ((h x hx y hy).2 hab) hab

namespace BarNatan

open Cobordism

namespace ArcDiagram

variable {ks : Fin 2 → ℕ} {ρ : Fin (ks 0) ≃ Fin (ks 1)} {O : ∀ i, Smoothing (ks i)}
  {B : Smoothing (ks 0)} (m : B.Renumbering ρ (O 1))

/-- A port of a cobordism from `B` to `O 0` on the circle that corresponds to a closed curve of
the two joined smoothings. -/
noncomputable def joinPort (l : ((joining ρ).smoothing O).Loop) : Port B (O 0) :=
  Function.surjInv (joinLoop_surjective m) l

/-- The closed curve of the chosen port of a closed curve is the curve. -/
theorem joinLoop_joinPort (l : ((joining ρ).smoothing O).Loop) : joinLoop m (joinPort m l) = l :=
  Function.surjInv_eq _ l

/-- The chosen port of the closed curve of a port lies on the circle of the port. -/
theorem onCircle_joinPort (x : Port B (O 0)) : B.OnCircle (O 0) (joinPort m (joinLoop m x)) x :=
  (joinLoop_eq_iff m _ _).1 (joinLoop_joinPort m _)

/-- The closed curves whose ports lie in a set that is a union of circles are as many as the
circles in the set. -/
theorem card_filter_joinPort (S : Finset (Port B (O 0)))
    (hS : ∀ x y, B.OnCircle (O 0) x y → x ∈ S → y ∈ S) :
    (Finset.univ.filter fun l => joinPort m l ∈ S).card = circleCount B (O 0) S := by
  have h1 : (Finset.univ.filter fun l => joinPort m l ∈ S) = S.image (joinLoop m) := by
    ext l
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · exact fun h => ⟨_, h.2, joinLoop_joinPort m l⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Finset.mem_univ _, hS _ _ (Smoothing.onCircle_symm _ _ (onCircle_joinPort m x)) hx⟩
  have h2 : S = ((Finset.univ.filter fun i : Fin (ks 0) => Sum.inl i ∈ S).image Sum.inl) ∪
      (Finset.univ.filter fun l : B.Loop ⊕ (O 0).Loop => Sum.inr l ∈ S).image Sum.inr := by
    ext x
    rcases x with i | l <;> simp
  rw [h1]
  conv_lhs => rw [h2]
  rw [Finset.image_union, Finset.card_union_of_disjoint]
  · unfold circleCount
    congr 1
    · rw [Finset.image_image]
      refine Finset.card_image_eq_card_image _ _ _ fun i _ j _ => ?_
      refine (joinLoop_eq_iff m (Sum.inl i) (Sum.inl j)).trans ?_
      have he := Smoothing.sameCircle_equivalence B (O 0)
      constructor
      · exact fun h => Finset.filter_congr fun x _ =>
          ⟨fun h' => he.trans (he.symm h) h', fun h' => he.trans h h'⟩
      · intro h
        have hj : j ∈ Finset.univ.filter (B.SameCircle (O 0) i) :=
          h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, he.refl j⟩
        exact (Finset.mem_filter.1 hj).2
    · rw [Finset.image_image]
      refine Finset.card_image_of_injective _ fun l l' h => ?_
      exact (joinLoop_eq_iff m (Sum.inr l) (Sum.inr l')).1 h
  · rw [Finset.disjoint_left]
    intro l hl hl'
    simp only [Finset.mem_image, exists_exists_and_eq_and] at hl hl'
    obtain ⟨i, -, rfl⟩ := hl
    obtain ⟨l, -, h⟩ := hl'
    exact (joinLoop_eq_iff m (Sum.inr l) (Sum.inl i)).1 h

variable (E : Smoothing 0) [IsEmpty E.Loop] (F : Cobordism B (O 0))

/-- **A cobordism bent** to a cobordism from the empty smoothing: the cobordism `F` from `B` to
`O 0`, regarded as a surface bounded by the circles of its boundary curve, which are the closed
curves of `O 0` joined to the mirror image of `B`. -/
noncomputable def bend : Cobordism E ((joining ρ).smoothing O) :=
  surf (Sum.elim isEmptyElim fun l => F.cls (joinPort m l)) (fun K => K.sup F.genus) F.closed

/-- Two closed curves bound one component of a bent cobordism when their ports lie on one
component. -/
theorem bend_rel (l l' : ((joining ρ).smoothing O).Loop) :
    (bend m E F).rel.r (Sum.inr (Sum.inr l)) (Sum.inr (Sum.inr l')) ↔
      F.rel.r (joinPort m l) (joinPort m l') := by
  change F.cls _ = F.cls _ ↔ _
  rw [F.cls_eq_iff_mem, F.mem_cls]
  exact ⟨F.rel.symm, F.rel.symm⟩

/-- The closed curves of two ports bound one component of a bent cobordism when the ports lie on
one component. -/
theorem bend_rel_joinLoop (x y : Port B (O 0)) :
    (bend m E F).rel.r (Sum.inr (Sum.inr (joinLoop m x))) (Sum.inr (Sum.inr (joinLoop m y))) ↔
      F.rel.r x y := by
  have h := fun x => (DottedCobordism.ofCobordism F).rel_of_onCircle (onCircle_joinPort m x)
  rw [bend_rel]
  exact ⟨fun h' => F.rel.trans (F.rel.symm (h x)) (F.rel.trans h' (h y)),
    fun h' => F.rel.trans (h x) (F.rel.trans h' (F.rel.symm (h y)))⟩

/-- The genus of the component of a bent cobordism bounded by a closed curve. -/
theorem bend_genus (l : ((joining ρ).smoothing O).Loop) :
    (bend m E F).genus (Sum.inr (Sum.inr l)) = F.genus (joinPort m l) :=
  F.sup_genus_cls _

/-- **The weights of the components of a bent cobordism**: inside a union of components, bending
raises the total weight by half the number of boundary points. -/
theorem weightIn_bend (S : Finset (Port B (O 0))) (hS : ∀ x ∈ S, ∀ y, F.rel.r x y → y ∈ S)
    (A : Finset (Port E ((joining ρ).smoothing O)))
    (hA : ∀ l, Sum.inr (Sum.inr l) ∈ A ↔ joinPort m l ∈ S) :
    (bend m E F).weightIn A = F.weightIn S +
      (Finset.univ.filter fun i : Fin (ks 0) => Even (i : ℕ) ∧ Sum.inl i ∈ S).card := by
  have hP : ∀ x, F.cls x ∈ S.image F.cls ↔ x ∈ S := fun x => by
    refine ⟨fun h => ?_, Finset.mem_image_of_mem _⟩
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 h
    exact hS y hy x (F.mem_cls.1 (F.cls_eq_iff_mem.1 hyx.symm))
  have h1 := sum_partWeight_surf (O := E) (O' := (joining ρ).smoothing O)
    (Sum.elim isEmptyElim fun l => F.cls (joinPort m l)) (fun K => K.sup F.genus) F.closed
    (· ∈ S.image F.cls) A (by
      rintro (i | l | l)
      · exact i.elim0
      · exact isEmptyElim l
      · exact (hA l).trans (hP _).symm)
  have h2 := F.sum_partWeight S hS
  have h3 : ((Finset.univ.image (Sum.elim isEmptyElim fun l => F.cls (joinPort m l) :
      E.Loop ⊕ ((joining ρ).smoothing O).Loop → Finset (Port B (O 0)))).filter
        (· ∈ S.image F.cls)) = S.image F.cls := by
    refine Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.2 fun K hK => ?_)
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hK
    exact Finset.mem_image.2 ⟨Sum.inr (joinLoop m x), Finset.mem_univ _,
      F.cls_eq_of_rel ((DottedCobordism.ofCobordism F).rel_of_onCircle (onCircle_joinPort m x))⟩
  have h4 : (Finset.univ.filter fun x : E.Loop ⊕ ((joining ρ).smoothing O).Loop =>
      (Sum.elim isEmptyElim fun l => F.cls (joinPort m l) :
        E.Loop ⊕ ((joining ρ).smoothing O).Loop → Finset (Port B (O 0))) x ∈ S.image F.cls).card =
      circleCount B (O 0) S := by
    rw [← card_filter_joinPort m S fun x y h hx =>
      hS x hx y ((DottedCobordism.ofCobordism F).rel_of_onCircle h), card_filter_sum,
      Finset.filter_eq_empty_iff.2 fun l _ => isEmptyElim l, Finset.card_empty, zero_add]
    refine congrArg Finset.card (Finset.ext fun l => ?_)
    rw [Finset.mem_filter, Finset.mem_filter]
    exact and_congr_right fun _ => hP _
  rw [h3, h4] at h1
  unfold weightIn
  refine h1.trans ?_
  rw [h2, Finset.sum_sub_distrib, Finset.sum_const]
  unfold circleCount
  push_cast
  ring

end ArcDiagram

end BarNatan
