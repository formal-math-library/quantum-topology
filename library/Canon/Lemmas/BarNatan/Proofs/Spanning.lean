/-
Discs with dots and handles generate the cobordisms modulo the local relations.
-/
import Canon.Lemmas.BarNatan.Generation.Extremum
import Canon.Lemmas.BarNatan.Generation.Proofs.Generation
import Canon.Lemmas.BarNatan.Proofs.DiscsSaddle
import Canon.Lemmas.BarNatan.Proofs.DotRelations

/-!
# Discs with dots and handles

Every cobordism that begins with a smoothing without circles is, modulo the local relations, a
family of discs with dots and handles.  This is seen by composing it of elementary cobordisms.

## Main definitions and results

* `BarNatan.DiskCob3l.dotRing hb S`: the commutative ring of the handle and the dots on a smoothing.
* `BarNatan.DiskCob3l.IsDotted hb f`: the morphism `f` is a family of discs with dots and handles.
* `BarNatan.DiskCob3l.isDotted_map`: all cobordisms are of this kind.
-/

open Set Metric CategoryTheory

noncomputable section

namespace BarNatan

variable {B : Set ℂ} {S T T' : DiskCob3 B} {b : ℂ}

namespace DiskCob3

/-- An elementary saddle is a saddle over a round disc. -/
theorem IsPiece.exists_saddleAt {C : Set (ℂ × ℝ)} (hC : IsCobordism S T C) {a r : ℂ}
    (h : IsPiece a r (fun p => crossingFun (ramp (-1) 1 p.2) p.1) S.curve C) :
    ∃ k, SaddleAt S T C k (-1) := by
  let k : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ r h.ne_zero).trans (Homeomorph.addLeft a)
  refine ⟨k, hC, by norm_num, ?_, fun w t hw ht => ?_, fun z t hz => ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    have h1 : ‖a + r * w‖ ≤ ‖a‖ + ‖r‖ := by
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg r) (mem_closedBall_zero_iff.1 hw)
    exact mem_ball_zero_iff.2 (h1.trans_lt h.norm_add_norm_lt_one)
  · rw [neg_neg]
    exact h.inside w t hw ht
  · have h1 : ‖r‖ ≤ ‖z - a‖ := by
      by_contra! h1
      refine hz ⟨(z - a) / r, ?_, ?_⟩
      · rwa [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 h.ne_zero)]
      · change a + r * ((z - a) / r) = z
        rw [mul_div_cancel₀ _ h.ne_zero, add_sub_cancel]
    exact ⟨fun h2 => ⟨(h.outside z t h1 (hC.subset_solidCylinder h2).2).1 h2,
      (hC.subset_solidCylinder h2).2⟩, fun h2 => (h.outside z t h1 h2.2).2 h2.1⟩

end DiskCob3

namespace DiskCob3l

open DiskCob3 (IsCobordism SaddleAt AddsDisc discs elementary)

/-! ### The ring of the handle and the dots -/

variable (hb : b ∈ B)

/-- The ring of the handle and the dots on a smoothing. -/
def dotRing (S : DiskCob3 B) : Subring (End ((proj B).obj S)) :=
  Subring.closure (insert (handle hb S) (dotAt hb S '' S.curve))

variable {hb}

theorem handle_mem_dotRing : handle hb S ∈ dotRing hb S :=
  Subring.subset_closure (mem_insert _ _)

theorem dotAt_mem_dotRing {p : ℂ} (hp : p ∈ S.curve) : dotAt hb S p ∈ dotRing hb S :=
  Subring.subset_closure (mem_insert_of_mem _ (mem_image_of_mem _ hp))

instance : IsMulCommutative (dotRing hb S) := by
  refine Subring.isMulCommutative_closure ?_
  rintro x (rfl | ⟨p, hp, rfl⟩) y (rfl | ⟨q, hq, rfl⟩)
  · rfl
  · exact (handle_comm hb _).symm
  · exact handle_comm hb _
  · exact dotAt_comm hb hq hp

/-- Handles and dots pass through a morphism if the dots do. -/
theorem exists_comp_eq {f : (proj B).obj S ⟶ (proj B).obj T}
    (hf : ∀ p ∈ S.curve, ∃ q ∈ T.curve, dotAt hb S p ≫ f = f ≫ dotAt hb T q)
    {a : End ((proj B).obj S)} (ha : a ∈ dotRing hb S) : ∃ c ∈ dotRing hb T, a ≫ f = f ≫ c := by
  induction ha using Subring.closure_induction with
  | mem a ha =>
    rcases ha with rfl | ⟨p, hp, rfl⟩
    · exact ⟨_, handle_mem_dotRing, handle_comm hb f⟩
    · obtain ⟨q, hq, h⟩ := hf p hp
      exact ⟨_, dotAt_mem_dotRing hq, h⟩
  | zero => exact ⟨0, zero_mem _, Limits.zero_comp.trans Limits.comp_zero.symm⟩
  | one => exact ⟨1, one_mem _, (Category.id_comp f).trans (Category.comp_id f).symm⟩
  | add a a' _ _ h h' =>
    obtain ⟨c, hc, h⟩ := h
    obtain ⟨c', hc', h'⟩ := h'
    refine ⟨c + c', add_mem hc hc', ?_⟩
    rw [Preadditive.add_comp, h, h', Preadditive.comp_add]
  | neg a _ h =>
    obtain ⟨c, hc, h⟩ := h
    exact ⟨-c, neg_mem hc, by rw [Preadditive.neg_comp, h, Preadditive.comp_neg]⟩
  | mul a a' _ _ h h' =>
    obtain ⟨c, hc, h⟩ := h
    obtain ⟨c', hc', h'⟩ := h'
    refine ⟨c * c', mul_mem hc hc', ?_⟩
    rw [End.mul_def, End.mul_def, Category.assoc, h, reassoc_of% h']

/-- Dots and handles on a birth of a circle are below it, except for a dot on the circle. -/
theorem exists_birth_comp_eq {D : Set ℂ} (h : AddsDisc T T' D) {k : ℂ} (hk : k ∈ frontier D)
    {a : End ((proj B).obj T')} (ha : a ∈ dotRing hb T') : ∃ c ∈ dotRing hb T, ∃ d ∈ dotRing hb T,
      (proj B).map h.birth ≫ a = c ≫ (proj B).map h.birth +
        d ≫ (proj B).map h.birth ≫ dotAt hb T' k := by
  have hk' : k ∈ T'.curve := h.curve_eq ▸ Or.inr hk
  induction ha using Subring.closure_induction with
  | mem a ha =>
    rcases ha with rfl | ⟨p, hp, rfl⟩
    · exact ⟨_, handle_mem_dotRing, 0, zero_mem _, by
        rw [handle_comm hb, Limits.zero_comp, add_zero]⟩
    · rw [h.curve_eq] at hp
      rcases hp with hp | hp
      · exact ⟨_, dotAt_mem_dotRing hp, 0, zero_mem _, by
          rw [dotAt_comp_birth hb h hp, Limits.zero_comp, add_zero]⟩
      · refine ⟨0, zero_mem _, 1, one_mem _, ?_⟩
        rw [Limits.zero_comp, zero_add, dotAt_eq_of_isPreconnected hb h.isPreconnected_frontier
          (h.curve_eq ▸ subset_union_right) hp hk]
        exact (Category.id_comp _).symm
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by
      simp only [Limits.zero_comp, add_zero]
      exact Limits.comp_zero⟩
  | one => exact ⟨1, one_mem _, 0, zero_mem _, by
      rw [Limits.zero_comp, add_zero]
      exact (Category.comp_id _).trans (Category.id_comp _).symm⟩
  | add a a' _ _ h h' =>
    obtain ⟨c, hc, d, hd, h⟩ := h
    obtain ⟨c', hc', d', hd', h'⟩ := h'
    refine ⟨c + c', add_mem hc hc', d + d', add_mem hd hd', ?_⟩
    rw [Preadditive.comp_add, h, h', Preadditive.add_comp, Preadditive.add_comp]
    abel
  | neg a _ h =>
    obtain ⟨c, hc, d, hd, h⟩ := h
    refine ⟨-c, neg_mem hc, -d, neg_mem hd, ?_⟩
    rw [Preadditive.comp_neg, h, Preadditive.neg_comp, Preadditive.neg_comp, neg_add]
  | mul a a' ha _ h1 h2 =>
    obtain ⟨c, hc, d, hd, h1⟩ := h1
    obtain ⟨c', hc', d', hd', h2⟩ := h2
    have h3 : (proj B).map h.birth ≫ dotAt hb T' k ≫ dotAt hb T' k =
        -(handle hb T ≫ (proj B).map h.birth ≫ dotAt hb T' k) := by
      rw [dotAt_comp_dotAt hb hk', Preadditive.comp_neg, ← Category.assoc,
        ← handle_comm hb ((proj B).map h.birth), Category.assoc]
    have h4 : dotAt hb T' k ≫ a = a ≫ dotAt hb T' k :=
      setLike_mul_comm (s := dotRing hb T') ha (dotAt_mem_dotRing hk')
    refine ⟨c * c', mul_mem hc hc', c' ≫ d + d' ≫ c - d' ≫ d ≫ handle hb T, ?_, ?_⟩
    · exact sub_mem (add_mem (mul_mem hd hc') (mul_mem hc hd'))
        (mul_mem (mul_mem handle_mem_dotRing hd) hd')
    · have h5 : ((proj B).map h.birth ≫ dotAt hb T' k) ≫ a =
          c ≫ (proj B).map h.birth ≫ dotAt hb T' k -
            d ≫ handle hb T ≫ (proj B).map h.birth ≫ dotAt hb T' k := by
        rw [Category.assoc, h4, ← Category.assoc, h1, Preadditive.add_comp, Category.assoc,
          Category.assoc, Category.assoc, h3, Preadditive.comp_neg, sub_eq_add_neg]
      change (proj B).map h.birth ≫ a' ≫ a = (c' ≫ c) ≫ (proj B).map h.birth +
        (c' ≫ d + d' ≫ c - d' ≫ d ≫ handle hb T : (proj B).obj T ⟶ (proj B).obj T) ≫
          (proj B).map h.birth ≫ dotAt hb T' k
      rw [← Category.assoc, h2, Preadditive.add_comp, Category.assoc, h1, Category.assoc, h5]
      simp only [Preadditive.add_comp, Preadditive.sub_comp, Preadditive.comp_add,
        Preadditive.comp_sub, Category.assoc]
      abel

/-- Dots pass through a saddle. -/
theorem exists_dotAt_comp_saddle {C : Set (ℂ × ℝ)} {k : ℂ ≃ₜ ℂ} {a : ℝ} (h : SaddleAt T T' C k a)
    {p : ℂ} (hp : p ∈ T.curve) : ∃ q ∈ T'.curve,
      dotAt hb T p ≫ (proj B).map (DiskCob3.homMk C h.isCobordism) =
        (proj B).map (DiskCob3.homMk C h.isCobordism) ≫ dotAt hb T' q := by
  have h0 : (0 : ℝ) < 3 / 4 := by norm_num
  have hK : ∃ n : ℂ ≃ₜ ℂ, n '' closedBall 0 1 = k '' closedBall 0 (3 / 4) :=
    ⟨(Homeomorph.smulOfNeZero (3 / 4 : ℝ) h0.ne').trans k, DiskCob3.image_smul_closedBall h0.le k⟩
  have hK1 : k '' closedBall 0 (3 / 4) ⊆ ball 0 1 :=
    (image_mono (closedBall_subset_closedBall (by norm_num))).trans h.image_subset
  have key : ∀ q ∈ T.curve, q ∉ k '' closedBall 0 (3 / 4) → q ∈ T'.curve ∧
      dotAt hb T q ≫ (proj B).map (DiskCob3.homMk C h.isCobordism) =
        (proj B).map (DiskCob3.homMk C h.isCobordism) ≫ dotAt hb T' q := fun q hq hqK =>
    ⟨(h.isCobordism.mem_curve_iff_of_isVerticalOff h.isVerticalOff hqK).1 hq,
      dotAt_comp hb h.isCobordism hK hK1 h.isVerticalOff hq hqK⟩
  by_cases hpK : p ∈ k '' closedBall 0 (3 / 4)
  · obtain ⟨w, hw, rfl⟩ := hpK
    obtain ⟨q, -, hq, -, -, -, ⟨A, hA, hAc, h1, h2⟩, -⟩ :=
      h.exists_ends ((mem_closedBall_zero_iff.1 hw).trans_lt (by norm_num)) hp
    obtain ⟨h3, h4⟩ := key _ (hA h2).1 fun h4 =>
      hq.not_ge (mem_closedBall_zero_iff.1 (k.injective.mem_set_image.1 h4))
    rw [dotAt_eq_of_isPreconnected hb hAc (hA.trans inter_subset_left) h1 h2]
    exact ⟨_, h3, h4⟩
  · exact ⟨p, key p hp hpK⟩

/-! ### Dotted discs -/

variable (hb) in
/-- The morphism `f` is a family of discs with dots and handles. -/
def IsDotted (f : (proj B).obj S ⟶ (proj B).obj T) : Prop :=
  ∃ a ∈ dotRing hb T, f = (proj B).map (discs S.finite S T) ≫ a

variable {f : (proj B).obj S ⟶ (proj B).obj T}

theorem isDotted_discs : IsDotted hb ((proj B).map (discs S.finite S T)) :=
  ⟨1, one_mem _, (Category.comp_id _).symm⟩

namespace IsDotted

variable (hf : IsDotted hb f)

include hf

/-- Dotted discs followed by a morphism through which dots pass. -/
theorem comp {g : (proj B).obj T ⟶ (proj B).obj T'}
    (hg : ∀ p ∈ T.curve, ∃ q ∈ T'.curve, dotAt hb T p ≫ g = g ≫ dotAt hb T' q)
    (h : IsDotted hb ((proj B).map (discs S.finite S T) ≫ g)) : IsDotted hb (f ≫ g) := by
  obtain ⟨a, ha, rfl⟩ := hf
  obtain ⟨c, hc, h1⟩ := exists_comp_eq hg ha
  obtain ⟨d, hd, h2⟩ := h
  refine ⟨c * d, mul_mem hc hd, ?_⟩
  rw [Category.assoc, h1, ← Category.assoc, h2, Category.assoc]
  rfl

theorem comp_saddle (hB1 : ∀ b ∈ B, ‖b‖ = 1) {C : Set (ℂ × ℝ)} {k : ℂ ≃ₜ ℂ} {a : ℝ}
    (h : SaddleAt T T' C k a) :
    IsDotted hb (f ≫ (proj B).map (DiskCob3.homMk C h.isCobordism)) := by
  refine hf.comp (fun p hp => exists_dotAt_comp_saddle h hp) ?_
  rcases DiskCob3.discs_comp_saddle (S := S) S.finite hB1 h with h1 | h1
  · rw [← (proj B).map_comp, h1]
    exact isDotted_discs
  · obtain ⟨p, hp, q, hq, h2⟩ := exists_saddle_comp_reverse hb h.reverse
    rw [h1, (proj B).map_comp, Category.assoc]
    refine ⟨_, add_mem (add_mem (dotAt_mem_dotRing hp) (dotAt_mem_dotRing hq)) handle_mem_dotRing,
      congrArg _ ?_⟩
    rw [← DiskCob3.reverse_homMk, DiskCob3.reverse_reverse] at h2
    exact h2

theorem comp_birth {D : Set ℂ} (h : AddsDisc T T' D) : IsDotted hb (f ≫ (proj B).map h.birth) := by
  refine hf.comp (fun p hp => ⟨p, h.curve_eq ▸ Or.inl hp, dotAt_comp_birth hb h hp⟩) ?_
  rw [← (proj B).map_comp, DiskCob3.discs_comp_birth]
  exact isDotted_discs

theorem comp_death {D : Set ℂ} (h : AddsDisc T' T D) : IsDotted hb (f ≫ (proj B).map h.death) := by
  obtain ⟨a, ha, rfl⟩ := hf
  obtain ⟨k, hk⟩ : (frontier D).Nonempty := by
    obtain ⟨g, hg⟩ := h.isDisc
    rw [← hg, ← g.image_frontier, frontier_closedBall _ one_ne_zero]
    exact ((NormedSpace.sphere_nonempty (x := (0 : ℂ))).2 zero_le_one).image _
  obtain ⟨c, -, d, hd, h1⟩ := exists_birth_comp_eq h hk ha
  refine ⟨d, hd, ?_⟩
  rw [← DiskCob3.discs_comp_birth S.finite h, (proj B).map_comp, Category.assoc, Category.assoc,
    ← Category.assoc ((proj B).map h.birth), h1, Preadditive.add_comp, Category.assoc,
    h.birth_comp_death, Limits.comp_zero, zero_add, Category.assoc, Category.assoc,
    birth_comp_dotAt_comp_death hb h hk]
  exact congrArg _ (Category.comp_id _)

theorem comp_elementary (hB1 : ∀ b ∈ B, ‖b‖ = 1) {g : T ⟶ T'} (hg : elementary B g) :
    IsDotted hb (f ≫ (proj B).map g) := by
  cases hg with
  | ofCarries hg =>
    refine hf.comp (fun p hp => ⟨_, hg.image_eq ▸ mem_image_of_mem _ hp,
      dotAt_comp_traceIso hb hg hp⟩) ?_
    rw [← (proj B).map_comp, DiskCob3.discs_comp_traceIso_hom]
    exact isDotted_discs
  | saddle hC h =>
    obtain ⟨k, hk⟩ := DiskCob3.IsPiece.exists_saddleAt hC h
    exact hf.comp_saddle hB1 hk
  | birth hC h =>
    obtain ⟨D, hD, h1⟩ := DiskCob3.exists_homMk_eq_birth hC h
    rw [h1]
    exact hf.comp_birth hD
  | death hC h =>
    obtain ⟨D, hD, h1⟩ := DiskCob3.exists_homMk_eq_death hC h
    rw [h1]
    exact hf.comp_death hD

end IsDotted

variable (hb) in
/-- **All cobordisms are dotted discs**, if they begin with a smoothing without circles. -/
theorem isDotted_map (hB1 : ∀ b ∈ B, ‖b‖ = 1) (hS : S.IsCircleFree) (g : S ⟶ T) :
    IsDotted hb ((proj B).map g) := by
  have hg : (elementary B).multiplicativeClosure g := by
    rw [DiskCob3.multiplicativeClosure_elementary S.finite hB1]
    trivial
  have h1 : IsDotted hb (𝟙 ((proj B).obj S)) := by
    rw [← (proj B).map_id, DiskCob3.id_eq_discs S.finite hS]
    exact isDotted_discs
  induction hg with
  | of g hg =>
    have := h1.comp_elementary hB1 hg
    rwa [Category.id_comp] at this
  | id S => exact h1
  | comp_of f g _ hg ih =>
    rw [(proj B).map_comp]
    exact (ih hS h1).comp_elementary hB1 hg

end DiskCob3l

end BarNatan

end
