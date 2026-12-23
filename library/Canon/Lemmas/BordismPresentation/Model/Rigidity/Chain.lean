/-
Chains of halved pieces, and the pieces of a gluing.
-/
import Canon.Lemmas.BordismPresentation.Model.Rigidity.RealArcs

/-!
# Chains of halved pieces

A piece with three arcs, two of whose circles have further pieces attached, is halved along four
arcs when the pieces have three arcs between them or are cylinders; and so is a chain of four
pieces, a cylinder, two pairs of pants and a cylinder.  In a gluing the halves of the components
are halved pieces whose rim is made of the outer ends and of the seam.

## Main results

* `IsHalvedIn.chain₃`, `IsHalvedIn.chain₄`: the chains.
* `IsHalvedIn.glueL`, `IsHalvedIn.glueR`: pieces in a gluing.
* `IsHalvedIn.isHalved`: a halved piece which is everything is a halved bordism.
-/

open scoped Manifold ContDiff
open Set Function BordismB Manifold BallCut

noncomputable section

namespace BordismPresentation.Rigidity

section Chains

variable {X : Type*} [TopologicalSpace X] [T2Space X] {E : Set X} {κ₁ κ₃ : Type*}
  {H₁ H₂ H₃ : Bool → Set X} {e₁ : Fin 2 ⊕ κ₁ → Set X} {e₂ : Fin 3 → Set X}
  {e₃ : Fin 2 ⊕ κ₃ → Set X} {c₁ c₂ : circle.carrier → X}

/-- **A chain of three pieces**: the middle one has three arcs, and the two others are attached
along the circle through its first two arcs and the circle through its last two. -/
theorem IsHalvedIn.chain₃ (h₁ : IsHalvedIn E H₁ e₁) (h₂ : IsHalvedIn E H₂ e₂)
    (h₃ : IsHalvedIn E H₃ e₃) (hc₁ : Continuous c₁) (hi₁ : Injective c₁) (hE₁ : ∀ v, c₁ v ∈ E)
    (hm₁ : ∀ b v, (c₁ v ∈ H₂ b ↔ v ∈ halfCircle b) ∧ (c₁ v ∈ H₁ b ↔ v ∈ halfCircle b))
    (hc₂ : Continuous c₂) (hi₂ : Injective c₂) (hE₂ : ∀ v, c₂ v ∈ E)
    (hm₂ : ∀ b v, (c₂ v ∈ H₂ b ↔ v ∈ halfCircle b) ∧ (c₂ v ∈ H₃ b ↔ v ∈ halfCircle b))
    (h₂₁ : ∀ b b', H₂ b ∩ H₁ b' ⊆ range c₁) (h₂₃ : ∀ b b', H₂ b ∩ H₃ b' ⊆ range c₂)
    (h₁₃ : ∀ b b', Disjoint (H₁ b) (H₃ b'))
    (hp₁ : ∀ i, c₁ (realPoint i) ∈ e₂ ((![0, 1] : Fin 2 → Fin 3) i) ∧
      c₁ (realPoint i) ∈ e₁ (.inl i))
    (hp₂ : ∀ i, c₂ (realPoint i) ∈ e₂ ((![1, 2] : Fin 2 → Fin 3) i) ∧
      c₂ (realPoint i) ∈ e₃ (.inl i)) :
    ∃ e : (Fin 3 ⊕ κ₁) ⊕ κ₃ → Set X,
      IsHalvedIn ((E \ range c₁) \ range c₂) (fun b => H₂ b ∪ H₁ b ∪ H₃ b) e ∧
      (∀ k, e₂ k ⊆ e (.inl (.inl k))) ∧
      (∀ i, e₁ (.inl i) ⊆ e (.inl (.inl ((![0, 1] : Fin 2 → Fin 3) i)))) ∧
      (∀ l, e₁ (.inr l) ⊆ e (.inl (.inr l))) ∧
      (∀ i, e₃ (.inl i) ⊆ e (.inl (.inl ((![1, 2] : Fin 2 → Fin 3) i)))) ∧
      ∀ l, e₃ (.inr l) ⊆ e (.inr l) := by
  have hd : ∀ {b b' : Bool} {x}, x ∈ H₁ b → x ∈ H₃ b' → False := fun h h' =>
    disjoint_left.1 (h₁₃ _ _) h h'
  have hinj₁ : Injective (![0, 1] : Fin 2 → Fin 3) := by decide
  have hinj₂ : Injective (![1, 2] : Fin 2 → Fin 3) := by decide
  have hhalf : ∀ v : circle.carrier, ∃ b, v ∈ halfCircle b := fun v => by
    rcases halfCircle_union.symm.subset (mem_univ v) with h | h
    exacts [⟨_, h⟩, ⟨_, h⟩]
  have h₂₁' := h₂.attachCircle h₁ hc₁ hi₁ hE₁ (fun b v => (hm₁ b v).1) (fun b v => (hm₁ b v).2)
    h₂₁ hinj₁ hp₁
  have h₃' : IsHalvedIn (E \ range c₁) H₃ e₃ := h₃.congr fun b x hx =>
    ⟨fun h => ⟨h, by
      rintro ⟨v, rfl⟩
      obtain ⟨b', hb'⟩ := hhalf v
      exact hd ((hm₁ b' v).2.2 hb') hx⟩, And.left⟩
  have h := h₂₁'.attachCircle h₃' hc₂ hi₂ ?_ ?_ (fun b v => (hm₂ b v).2) ?_
    (Sum.inl_injective.comp hinj₂) fun i => ⟨.inl (hp₂ i).1, (hp₂ i).2⟩
  · exact ⟨_, h, fun k x hx => .inl (.inl hx),
      fun i x hx => .inl (.inr (mem_iUnion₂.2 ⟨i, rfl, hx⟩)), fun l x hx => .inl hx,
      fun i x hx => .inr (mem_iUnion₂.2 ⟨i, rfl, hx⟩), fun l x hx => hx⟩
  · intro v
    obtain ⟨b, hb⟩ := hhalf v
    refine ⟨hE₂ v, ?_⟩
    rintro ⟨w, hw⟩
    obtain ⟨b', hb'⟩ := hhalf w
    exact hd ((hm₁ b' w).2.2 hb') (hw.symm ▸ (hm₂ b v).2.2 hb)
  · intro b v
    refine ⟨fun h => h.elim (hm₂ b v).1.1 fun h' => ?_, fun h => .inl ((hm₂ b v).1.2 h)⟩
    obtain ⟨b', hb'⟩ := hhalf v
    exact (hd h' ((hm₂ b' v).2.2 hb')).elim
  · rintro b b' x ⟨hx | hx, hx'⟩
    exacts [h₂₃ b b' ⟨hx, hx'⟩, (hd hx hx').elim]

/-- **A chain of four pieces**: a cylinder, two pairs of pants and a cylinder.  The points named
are on the four arcs in their order. -/
theorem IsHalvedIn.chain₄ {H₄ : Bool → Set X} {e₁ : Fin 2 ⊕ Empty → Set X}
    {e₃ : Fin 2 ⊕ Unit → Set X} {e₄ : Fin 2 ⊕ Empty → Set X} {c₃ : circle.carrier → X}
    (h₁ : IsHalvedIn E H₁ e₁) (h₂ : IsHalvedIn E H₂ e₂) (h₃ : IsHalvedIn E H₃ e₃)
    (h₄ : IsHalvedIn E H₄ e₄) (hc₁ : Continuous c₁) (hi₁ : Injective c₁) (hE₁ : ∀ v, c₁ v ∈ E)
    (hm₁ : ∀ b v, (c₁ v ∈ H₂ b ↔ v ∈ halfCircle b) ∧ (c₁ v ∈ H₁ b ↔ v ∈ halfCircle b))
    (hc₂ : Continuous c₂) (hi₂ : Injective c₂) (hE₂ : ∀ v, c₂ v ∈ E)
    (hm₂ : ∀ b v, (c₂ v ∈ H₂ b ↔ v ∈ halfCircle b) ∧ (c₂ v ∈ H₃ b ↔ v ∈ halfCircle b))
    (hc₃ : Continuous c₃) (hi₃ : Injective c₃) (hE₃ : ∀ v, c₃ v ∈ E)
    (hm₃ : ∀ b v, (c₃ v ∈ H₃ b ↔ v ∈ halfCircle b) ∧ (c₃ v ∈ H₄ b ↔ v ∈ halfCircle b))
    (h₂₁ : ∀ b b', H₂ b ∩ H₁ b' ⊆ range c₁) (h₂₃ : ∀ b b', H₂ b ∩ H₃ b' ⊆ range c₂)
    (h₃₄ : ∀ b b', H₃ b ∩ H₄ b' ⊆ range c₃) (h₁₃ : ∀ b b', Disjoint (H₁ b) (H₃ b'))
    (h₁₄ : ∀ b b', Disjoint (H₁ b) (H₄ b')) (h₂₄ : ∀ b b', Disjoint (H₂ b) (H₄ b'))
    (hp₁ : ∀ i, c₁ (realPoint i) ∈ e₂ ((![0, 1] : Fin 2 → Fin 3) i) ∧
      c₁ (realPoint i) ∈ e₁ (.inl i))
    (hp₂ : ∀ i, c₂ (realPoint i) ∈ e₂ ((![1, 2] : Fin 2 → Fin 3) i) ∧
      c₂ (realPoint i) ∈ e₃ (.inl i))
    (hp₃ : ∀ i, c₃ (realPoint i) ∈ e₃ ((![.inl 1, .inr ()] : Fin 2 → Fin 2 ⊕ Unit) i) ∧
      c₃ (realPoint i) ∈ e₄ (.inl i)) :
    ∃ e : Fin 4 → Set X,
      IsHalvedIn (((E \ range c₁) \ range c₂) \ range c₃)
        (fun b => H₂ b ∪ H₁ b ∪ H₃ b ∪ H₄ b) e ∧
      c₁ (realPoint 0) ∈ e 0 ∧ c₁ (realPoint 1) ∈ e 1 ∧ c₂ (realPoint 1) ∈ e 2 ∧
        c₃ (realPoint 1) ∈ e 3 := by
  obtain ⟨e, he, k₂, -, -, k₃, k₃'⟩ := h₁.chain₃ h₂ h₃ hc₁ hi₁ hE₁ hm₁ hc₂ hi₂ hE₂ hm₂ h₂₁ h₂₃ h₁₃
    hp₁ hp₂
  have hd : ∀ {b b' : Bool} {x}, x ∈ H₁ b ∨ x ∈ H₂ b → x ∈ H₄ b' → False := fun h h' =>
    h.elim (fun h => disjoint_left.1 (h₁₄ _ _) h h') fun h => disjoint_left.1 (h₂₄ _ _) h h'
  have hhalf : ∀ v : circle.carrier, ∃ b, v ∈ halfCircle b := fun v => by
    rcases halfCircle_union.symm.subset (mem_univ v) with h | h
    exacts [⟨_, h⟩, ⟨_, h⟩]
  have hc₁₄ : ∀ v b, c₁ v ∉ H₄ b := fun v b h => by
    obtain ⟨b', hb'⟩ := hhalf v
    exact hd (.inl ((hm₁ b' v).2.2 hb')) h
  have hc₂₄ : ∀ v b, c₂ v ∉ H₄ b := fun v b h => by
    obtain ⟨b', hb'⟩ := hhalf v
    exact hd (.inr ((hm₂ b' v).1.2 hb')) h
  have h₄' : IsHalvedIn ((E \ range c₁) \ range c₂) H₄ e₄ := h₄.congr fun b x hx =>
    ⟨fun h => ⟨⟨h, fun ⟨v, hv⟩ => hc₁₄ v b (hv ▸ hx)⟩, fun ⟨v, hv⟩ => hc₂₄ v b (hv ▸ hx)⟩,
      fun h => h.1.1⟩
  let a : Fin 2 → (Fin 3 ⊕ Empty) ⊕ Unit := ![.inl (.inl 2), .inr ()]
  have h := he.attachCircle h₄' hc₃ hi₃ ?_ ?_ (fun b v => (hm₃ b v).2) ?_ (a := a)
    (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [a]) fun i => ⟨?_, (hp₃ i).2⟩
  · let σ : Fin 4 → ((Fin 3 ⊕ Empty) ⊕ Unit) ⊕ Empty :=
      ![.inl (.inl (.inl 0)), .inl (.inl (.inl 1)), .inl (.inl (.inl 2)), .inl (.inr ())]
    refine ⟨_, h.reindex (σ := σ) (by unfold σ; decide), .inl (k₂ 0 (hp₁ 0).1),
      .inl (k₂ 1 (hp₁ 1).1), .inl (k₂ 2 (hp₂ 1).1), .inl (k₃' () (hp₃ 1).1)⟩
  · intro v
    refine ⟨⟨hE₃ v, ?_⟩, ?_⟩ <;> rintro ⟨w, hw⟩ <;> obtain ⟨b, hb⟩ := hhalf v
    exacts [hc₁₄ w b (hw.symm ▸ (hm₃ b v).2.2 hb), hc₂₄ w b (hw.symm ▸ (hm₃ b v).2.2 hb)]
  · intro b v
    refine ⟨fun h => h.elim (fun h' => ?_) (hm₃ b v).1.1, fun h => .inr ((hm₃ b v).1.2 h)⟩
    obtain ⟨b', hb'⟩ := hhalf v
    exact (hd h'.symm ((hm₃ b' v).2.2 hb')).elim
  · rintro b b' x ⟨(hx | hx) | hx, hx'⟩
    exacts [(hd (.inr hx) hx').elim, (hd (.inl hx) hx').elim, h₃₄ b b' ⟨hx, hx'⟩]
  · fin_cases i
    exacts [k₃ 1 (hp₃ 0).1, k₃' () (hp₃ 1).1]

end Chains

section Gluing

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {f : BordismB M N} {g : BordismB N P}

/-- The outer ends are off the seam. -/
theorem disjoint_endsSet_seamSet : Disjoint (endsSet (glue f g)) (seamSet f g) := by
  refine disjoint_left.2 ?_
  rintro z (⟨x, rfl⟩ | ⟨x, rfl⟩) ⟨y, hy⟩
  · exact f.inCollar_ne_outCollar (halfLineMk 0, x) (halfLineMk 0, y)
      (injective_glueInl f g hy).symm
  · obtain ⟨w, -, h⟩ := (glueInl_eq_glueInr_iff f g _ _).1 hy
    exact g.inCollar_ne_outCollar (halfLineMk 0, w) (halfLineMk 0, x) h.symm

/-- A halved piece of the first bordism is one of the gluing, with the seam on the rim. -/
theorem IsHalvedIn.glueL {H : Bool → Set f.carrier} {κ : Type*} {e : κ → Set f.carrier}
    (h : IsHalvedIn (endsSet f) H e) :
    IsHalvedIn (endsSet (BordismB.glue f g) ∪ seamSet f g) (fun b => BordismB.glueL f g '' H b)
      fun k => BordismB.glueL f g '' e k :=
  h.image (isGluing_glueL_glueR f g).continuous_left (injective_glueInl f g) glueL_mem_endsSet_iff

/-- A halved piece of the second bordism is one of the gluing, with the seam on the rim. -/
theorem IsHalvedIn.glueR {H : Bool → Set g.carrier} {κ : Type*} {e : κ → Set g.carrier}
    (h : IsHalvedIn (endsSet g) H e) :
    IsHalvedIn (endsSet (BordismB.glue f g) ∪ seamSet f g) (fun b => BordismB.glueR f g '' H b)
      fun k => BordismB.glueR f g '' e k :=
  h.image (isGluing_glueL_glueR f g).continuous_right (injective_glueInr f g) glueR_mem_endsSet_iff

variable {M' N' : ClosedOrientedManifold m} {f₁ : BordismB M N} {f₂ : BordismB M' N'}

/-- A halved piece of the first summand is one of the disjoint union. -/
theorem IsHalvedIn.sumInl {H : Bool → Set f₁.carrier} {κ : Type*} {e : κ → Set f₁.carrier}
    (h : IsHalvedIn (endsSet f₁) H e) :
    IsHalvedIn (endsSet (f₁.sum f₂)) (fun b => (Sum.inl '' H b : Set (f₁.sum f₂).carrier))
      fun k => Sum.inl '' e k :=
  h.image continuous_inl Sum.inl_injective mem_endsSet_sum_inl_iff

/-- A halved piece of the second summand is one of the disjoint union. -/
theorem IsHalvedIn.sumInr {H : Bool → Set f₂.carrier} {κ : Type*} {e : κ → Set f₂.carrier}
    (h : IsHalvedIn (endsSet f₂) H e) :
    IsHalvedIn (endsSet (f₁.sum f₂)) (fun b => (Sum.inr '' H b : Set (f₁.sum f₂).carrier))
      fun k => Sum.inr '' e k :=
  h.image continuous_inr Sum.inr_injective mem_endsSet_sum_inr_iff

end Gluing

/-- A bordism with a halved piece which is all of it is halved. -/
theorem IsHalvedIn.isHalved {m : ℕ} {M N : ClosedOrientedManifold m} {S : BordismB M N}
    {E : Set S.carrier} {H H' : Bool → Set S.carrier} {κ : Type*} {e : κ → Set S.carrier}
    (h : IsHalvedIn E H e) (hH : ∀ b, H b = H' b) (hE : ∀ x, x ∈ E ↔ x ∈ endsSet S)
    (hcover : H' true ∪ H' false = univ) : IsHalved S H' e := by
  obtain rfl : H = H' := funext hH
  exact ⟨h.congr fun _ x _ => hE x, hcover⟩

end BordismPresentation.Rigidity
