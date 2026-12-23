/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookStaticDims
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.TetraColours
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.RestTransfers

/-!
# The tetrahedra of the flips at rest

Degrees that follow the excursions at rest from those of a row have at each flip the tetrahedron
of its kind, on the way out and back.  The stage before a flip is that after the flips that
prepare it, and the stages of the row all have the degrees of the row.

## Main definitions

* `DefectTQFT.BookPage.restTetra`: the tetrahedron of a kind of flip at rest over a row.
* `DefectTQFT.BookPage.Follows`: degrees carried along a list of flips.

## Main results

* `DefectTQFT.BookPage.ofDeg_restTetra`: a flip at rest has this tetrahedron.
* `DefectTQFT.BookPage.exists_follows_staticFlips`: the flips of the excursions at rest.
-/

noncomputable section

universe w'

namespace DefectTQFT.BookPage

open SurgeryHQFT.OpenBook.Stages (Flip Index number staticFlips staticWalks)
open SurgeryHQFT.OpenBook.Cell (RestKind restFlip)
open SurgeryHQFT.OpenBook.Model (Vertex)

variable {G : Type w'} [Group G] {ι : Type} {V : Type*} {N : ℕ}

/-- **Degrees carried along a list of flips**: there are degrees between them. -/
def Follows : List (Flip V N) → (Fin N → Fin 3 → Fin 3 → G) → (Fin N → Fin 3 → Fin 3 → G) → Prop
  | [], D, D' => D' = D
  | f :: l, D, D' => ∃ D₁ T, IsFlipDegree f D D₁ T ∧ Follows l D₁ D'

/-- **Walks there and back**, one after another, come from the first degrees each. -/
theorem exists_walk_of_walks {D : ℕ → Fin N → Fin 3 → Fin 3 → G} {T : ℕ → Fin 4 → Fin 4 → G} :
    ∀ (L : List (List (Flip V N))) (k : ℕ),
      (∀ m f, (L.flatMap fun E => E ++ E.reverse.map Flip.back)[m]? = some f →
        IsFlipDegree f (D (k + m)) (D (k + m + 1)) (T (k + m))) →
      ∀ m f, (L.flatMap fun E => E ++ E.reverse.map Flip.back)[m]? = some f →
        ∃ E ∈ L, ∃ k' i, k' + i = k + m ∧ D k' = D k ∧
          (E ++ E.reverse.map Flip.back)[i]? = some f ∧
          ∀ j g, (E ++ E.reverse.map Flip.back)[j]? = some g →
            IsFlipDegree g (D (k' + j)) (D (k' + j + 1)) (T (k' + j))
  | [], _, _, m, f, hf => by simp at hf
  | E :: L, k, h, m, f, hf => by
    rw [List.flatMap_cons] at h hf
    have hE : ∀ j g, (E ++ E.reverse.map Flip.back)[j]? = some g →
        IsFlipDegree g (D (k + j)) (D (k + j + 1)) (T (k + j)) := fun j g hg => h j g (by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hg).1]
      exact hg)
    set ℓ := (E ++ E.reverse.map Flip.back).length with hℓ
    by_cases hm : m < ℓ
    · rw [List.getElem?_append_left hm] at hf
      exact ⟨E, List.mem_cons_self, k, m, rfl, rfl, hf, hE⟩
    rw [List.getElem?_append_right (Nat.le_of_not_lt hm)] at hf
    obtain ⟨E', hE', k', i, e, hk, hf', hw⟩ := exists_walk_of_walks L (k + ℓ) (fun j g hg => by
      rw [Nat.add_assoc k]
      refine h _ g ?_
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact hg) _ f hf
    refine ⟨E', List.mem_cons_of_mem E hE', k', i, by omega, hk.trans ?_, hf', hw⟩
    exact walk_back E k fun j g hg => ⟨_, hE j g hg⟩

/-! ### The kinds -/

/-- The ways out are the flips of the kinds, prepared. -/
theorem exists_restKind_of_mem : ∀ {n : ℕ} {E : List (Flip (Vertex n) (4 * (n + 1)))},
    E ∈ staticWalks n → ∃ s : RestKind n, E = s.prep ++ [s.flip]
  | 0, E, hE => by
    simp only [staticWalks, List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl
    exacts [⟨.cornerLeft 0, rfl⟩, ⟨.cornerRight 0, rfl⟩, ⟨.middle, rfl⟩]
  | 1, E, hE => by
    simp only [staticWalks, List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨.cornerLeft 1, rfl⟩, ⟨.cornerRight 1, rfl⟩, ⟨.lowRight, rfl⟩, ⟨.highLeft, rfl⟩,
      ⟨.sideLeft, rfl⟩, ⟨.lowLeft, rfl⟩, ⟨.sideRight, rfl⟩, ⟨.highRight, rfl⟩]
  | _ + 2, E, hE => by
    simp only [staticWalks, List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl
    exacts [⟨.cornerLeft _, rfl⟩, ⟨.cornerRight _, rfl⟩]

/-- A flip is prepared by none or by one that needs none. -/
theorem prep_cases {n : ℕ} (s : RestKind n) :
    s.prep = [] ∨ ∃ s₀ : RestKind n, s.prep = [s₀.flip] ∧ s₀.prep = [] := by
  cases s
  case sideLeft | lowLeft => exact .inr ⟨.cornerLeft 1, rfl, rfl⟩
  case sideRight | highRight => exact .inr ⟨.cornerRight 1, rfl, rfl⟩
  all_goals exact .inl rfl

/-- A flip at rest determines its kind and whether it is undone. -/
theorem restFlip_injective {n : ℕ} {s s' : RestKind n} {back back' : Bool}
    (h : restFlip s back = restFlip s' back') : s = s' ∧ back = back' := by
  have hp : s.flip.pair = s'.flip.pair := by
    have e := congrArg Flip.pair h
    cases back <;> cases back' <;> exact e
  have hs : s = s' := by
    have e₀ := congrFun hp false
    have e₁ := congrFun hp true
    cases s <;> cases s' <;>
      first
      | rfl
      | simp [RestKind.flip, SurgeryHQFT.OpenBook.Stages.cornerLeft,
          SurgeryHQFT.OpenBook.Stages.cornerRight, SurgeryHQFT.OpenBook.Stages.middleFlip,
          SurgeryHQFT.OpenBook.Stages.lowRightFlip, SurgeryHQFT.OpenBook.Stages.highLeftFlip,
          SurgeryHQFT.OpenBook.Stages.sideLeftFlip, SurgeryHQFT.OpenBook.Stages.lowLeftFlip,
          SurgeryHQFT.OpenBook.Stages.sideRightFlip, SurgeryHQFT.OpenBook.Stages.highRightFlip,
          SurgeryHQFT.OpenBook.Stages.quadFlip] at e₀ e₁
  subst hs
  refine ⟨rfl, ?_⟩
  have hP := congrArg Flip.positive h
  cases back <;> cases back' <;>
    simp [restFlip, SurgeryHQFT.OpenBook.Stages.Flip.back] at hP ⊢

/-- **The tetrahedron of a kind of flip at rest** over the degrees of a row. -/
def restTetra (d : ι → G) : ∀ {n : ℕ}, (Fin n → ι) → (Index n → Fin 3 → Fin 3 → G) → RestKind n →
    Tetra G
  | _, lab, D, .cornerLeft _ => leftTetra (rimOf D) (nextLeg (rimOf D) (rowOf lab D).blocks)
      (nextGap (rowOf lab D).last (rowOf lab D).blocks)
  | _, lab, D, .cornerRight _ => rightTetra (rimOf D) (rowOf lab D).last
      (((rowOf lab D).blocks.map Block.behindTop).getLastD (rimOf D).wt)
  | _, lab, D, .middle => middleTetra (rimOf D) (rowOf lab D).last
  | _, lab, D, .lowRight => lowRightTetra (rimOf D) (blockOf lab D 0) (rowOf lab D).last
  | _, lab, D, .highLeft => highLeftTetra d (rimOf D) (blockOf lab D 0)
  | _, lab, D, .sideLeft => sideLeftTetra (rimOf D) (blockOf lab D 0)
  | _, lab, D, .lowLeft => lowLeftTetra (rimOf D) (blockOf lab D 0)
  | _, lab, D, .sideRight => sideRightTetra (rimOf D) (blockOf lab D 0) (rowOf lab D).last
  | _, lab, D, .highRight => highRightTetra d (rimOf D) (blockOf lab D 0) (rowOf lab D).last

omit [Group G] in
/-- A tetrahedron is given by its six degrees. -/
theorem tetra_mk {g : Fin 4 → Fin 4 → G} {T : Tetra G} (h01 : g 0 1 = T.g01) (h02 : g 0 2 = T.g02)
    (h03 : g 0 3 = T.g03) (h12 : g 1 2 = T.g12) (h13 : g 1 3 = T.g13) (h23 : g 2 3 = T.g23) :
    Tetra.ofDeg g = T := by
  simp [Tetra.ofDeg, h01, h02, h03, h12, h13, h23]

section Tetra

variable {d : ι → G} {n : ℕ} {lab : Fin n → ι}
  {D₀ D₁ D₂ : Fin (4 * (n + 1)) → Fin 3 → Fin 3 → G} {T₀ : Fin 4 → Fin 4 → G}

omit [Group G] in
/-- The degree across the first gap. -/
theorem nextGap_rowOf (lab : Fin n → ι) (D : Index n → Fin 3 → Fin 3 → G) :
    nextGap (rowOf lab D).last (rowOf lab D).blocks = D (.inr (.inl (0, false))) 1 2 := by
  rcases n with _ | m
  · rfl
  · simp [rowOf, List.ofFn_succ, nextGap, blockOf]

/-- The side to the top behind the last gap. -/
theorem IsEdgeDegree.getLastD_behindTop {D : Index n → Fin 3 → Fin 3 → G}
    (h : IsEdgeDegree d lab D) :
    ((rowOf lab D).blocks.map Block.behindTop).getLastD (rimOf D).wt =
      D (.inr (.inl (Fin.last n, true))) 1 2 := by
  rcases n with _ | m
  · rfl
  · rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by simp [rowOf])]
    simp only [rowOf, List.map_ofFn, List.getElem_ofFn, List.length_ofFn, Option.getD_some]
    exact (h.gap_behind (Fin.last m)).symm

variable (hd : IsEdgeDegree d lab fun x => D₀ (number n x))

include hd

/-- The tetrahedron at the left corner. -/
theorem ofDeg_cornerLeft (hf : IsFlipDegree (RestKind.cornerLeft n).flip D₀ D₁ T₀) :
    Tetra.ofDeg T₀ = restTetra d lab (fun x => D₀ (number n x)) (.cornerLeft n) := by
  obtain ⟨e03, e12, e01, e13⟩ := cornerLeft_values hd hf
  exact tetra_mk e01 ((hf.lower true 0 1).symm.trans hd.gap_zero_front) e03 e12 e13
    ((hf.lower true 1 2).symm.trans (nextGap_rowOf lab fun x => D₀ (number n x)).symm)

/-- The tetrahedron at the right corner. -/
theorem ofDeg_cornerRight (hf : IsFlipDegree (RestKind.cornerRight n).flip D₀ D₁ T₀) :
    Tetra.ofDeg T₀ = restTetra d lab (fun x => D₀ (number n x)) (.cornerRight n) := by
  obtain ⟨e03, e12, e02⟩ := cornerRight_values hd hf
  exact tetra_mk ((hf.lower true 0 1).symm.trans (hd.gap_mid _)) e02 e03 e12
    ((hf.lower true 1 2).symm.trans hd.getLastD_behindTop.symm) (hf.lower false 1 2).symm

end Tetra

variable {d : ι → G}

/-- The tetrahedron in the middle. -/
theorem ofDeg_middle {lab : Fin 0 → ι} {D₀ D₁ : Fin (4 * (0 + 1)) → Fin 3 → Fin 3 → G}
    {T₀ : Fin 4 → Fin 4 → G} (hd : IsEdgeDegree d lab fun x => D₀ (number 0 x))
    (hf : IsFlipDegree RestKind.middle.flip D₀ D₁ T₀) :
    Tetra.ofDeg T₀ = restTetra d lab (fun x => D₀ (number 0 x)) .middle := by
  obtain ⟨e12, e03⟩ := middleFlip_values hd hf
  exact tetra_mk (hf.lower false 0 1).symm ((hf.lower false 0 2).symm.trans hd.gap_zero) e03 e12
    ((hf.lower true 0 2).symm.trans hd.gap_last) (hf.lower true 1 2).symm

section OneSlot

variable {lab : Fin 1 → ι} {D₀ D₁ D₂ : Fin (4 * (1 + 1)) → Fin 3 → Fin 3 → G}
  {T₀ T₁ : Fin 4 → Fin 4 → G} (hd : IsEdgeDegree d lab fun x => D₀ (number 1 x))

include hd

theorem ofDeg_lowRight (hf : IsFlipDegree RestKind.lowRight.flip D₀ D₁ T₀) :
    Tetra.ofDeg T₀ = restTetra d lab (fun x => D₀ (number 1 x)) .lowRight := by
  obtain ⟨e03, e12⟩ := lowRightFlip_values hd hf
  exact tetra_mk (hf.lower true 0 1).symm (hf.lower false 0 1).symm e03 e12
    (hf.lower true 1 2).symm ((hf.lower false 1 2).symm.trans (hd.lower 0))

theorem ofDeg_highLeft (hf : IsFlipDegree RestKind.highLeft.flip D₀ D₁ T₀) :
    Tetra.ofDeg T₀ = restTetra d lab (fun x => D₀ (number 1 x)) .highLeft := by
  obtain ⟨e03, e12⟩ := highLeftFlip_values hd hf
  exact tetra_mk ((hf.lower false 0 1).symm.trans (hd.upper 0))
    ((hf.lower true 0 1).symm.trans (hd.gap_mid 0)) e03 e12 (hf.lower false 1 2).symm
    (hf.lower true 1 2).symm

omit hd in
/-- The first flip keeps a triangle that is not at its diagonal. -/
theorem keep_row {f : Flip (Vertex 1) (4 * (1 + 1))} (hf : IsFlipDegree f D₀ D₁ T₀) {x : Index 1}
    (hx : ∀ b, f.pair b ≠ number 1 x) : D₁ (number 1 x) = D₀ (number 1 x) :=
  hf.keep _ hx

theorem ofDeg_sideLeft (hf : IsFlipDegree (RestKind.cornerLeft 1).flip D₀ D₁ T₀)
    (hg : IsFlipDegree RestKind.sideLeft.flip D₁ D₂ T₁) :
    Tetra.ofDeg T₁ = restTetra d lab (fun x => D₀ (number 1 x)) .sideLeft := by
  have hT := ofDeg_cornerLeft hd hf
  obtain ⟨e12, e03⟩ := sideLeftFlip_values hd hf hg
  have hk := keep_row hf (x := .inr (.inl (0, true))) fun b => by
    cases b <;> exact (number 1).injective.ne (by decide)
  exact tetra_mk
    ((hg.lower false 0 1).symm.trans ((hf.upper false 0 1).trans (congrArg Tetra.g12 hT)))
    ((hg.lower false 0 2).symm.trans ((hf.upper false 0 2).trans (congrArg Tetra.g13 hT)))
    e03 e12
    ((hg.lower true 0 2).symm.trans ((congrFun₂ hk 0 2).trans (hd.gap_top 0)))
    ((hg.lower true 1 2).symm.trans (congrFun₂ hk 1 2))

theorem ofDeg_lowLeft (hf : IsFlipDegree (RestKind.cornerLeft 1).flip D₀ D₁ T₀)
    (hg : IsFlipDegree RestKind.lowLeft.flip D₁ D₂ T₁) :
    Tetra.ofDeg T₁ = restTetra d lab (fun x => D₀ (number 1 x)) .lowLeft := by
  have hT := ofDeg_cornerLeft hd hf
  obtain ⟨e02, e13⟩ := lowLeftFlip_values hd hf hg
  have hk := keep_row hf (x := .inl (0, false)) fun b => by
    cases b <;> exact (number 1).injective.ne (by decide)
  exact tetra_mk
    ((hg.lower false 0 1).symm.trans ((hf.upper true 0 1).trans (congrArg Tetra.g01 hT)))
    e02 ((hg.lower true 0 2).symm.trans ((congrFun₂ hk 0 2).trans (hd.slot_leg 0)))
    ((hg.lower false 1 2).symm.trans ((hf.upper true 1 2).trans (congrArg Tetra.g12 hT)))
    e13 ((hg.lower true 1 2).symm.trans ((congrFun₂ hk 1 2).trans (hd.lower 0)))

theorem ofDeg_sideRight (hf : IsFlipDegree (RestKind.cornerRight 1).flip D₀ D₁ T₀)
    (hg : IsFlipDegree RestKind.sideRight.flip D₁ D₂ T₁) :
    Tetra.ofDeg T₁ = restTetra d lab (fun x => D₀ (number 1 x)) .sideRight := by
  have hT := ofDeg_cornerRight hd hf
  obtain ⟨e12, e03⟩ := sideRightFlip_values hd hf hg
  have hk := keep_row hf (x := .inr (.inl (1, false))) fun b => by
    cases b <;> exact (number 1).injective.ne (by decide)
  exact tetra_mk ((hg.lower true 0 1).symm.trans (congrFun₂ hk 0 1))
    ((hg.lower true 0 2).symm.trans ((congrFun₂ hk 0 2).trans (hd.gap_succ 0)))
    e03 e12
    ((hg.lower false 0 2).symm.trans ((hf.upper true 0 2).trans (congrArg Tetra.g02 hT)))
    ((hg.lower false 1 2).symm.trans ((hf.upper true 1 2).trans (congrArg Tetra.g12 hT)))

theorem ofDeg_highRight (hf : IsFlipDegree (RestKind.cornerRight 1).flip D₀ D₁ T₀)
    (hg : IsFlipDegree RestKind.highRight.flip D₁ D₂ T₁) :
    Tetra.ofDeg T₁ = restTetra d lab (fun x => D₀ (number 1 x)) .highRight := by
  have hT := ofDeg_cornerRight hd hf
  obtain ⟨e13, e02⟩ := highRightFlip_values hd hf hg
  have hk := keep_row hf (x := .inl (0, true)) fun b => by
    cases b <;> exact (number 1).injective.ne (by decide)
  exact tetra_mk
    ((hg.lower true 0 1).symm.trans ((congrFun₂ hk 0 1).trans (hd.upper 0)))
    e02 ((hg.lower true 0 2).symm.trans (congrFun₂ hk 0 2))
    ((hg.lower false 0 1).symm.trans ((hf.upper false 0 1).trans (congrArg Tetra.g12 hT)))
    e13
    ((hg.lower false 1 2).symm.trans ((hf.upper false 1 2).trans (congrArg Tetra.g23 hT)))

end OneSlot

/-- **A flip at rest has the tetrahedron of its kind.** -/
theorem ofDeg_restTetra {n : ℕ} {lab : Fin n → ι}
    {D₀ D' D'' : Fin (4 * (n + 1)) → Fin 3 → Fin 3 → G} {T : Fin 4 → Fin 4 → G}
    (hd : IsEdgeDegree d lab fun x => D₀ (number n x)) (s : RestKind n)
    (hp : Follows s.prep D₀ D') (hf : IsFlipDegree s.flip D' D'' T) :
    Tetra.ofDeg T = restTetra d lab (fun x => D₀ (number n x)) s := by
  cases s with
  | cornerLeft => cases hp; exact ofDeg_cornerLeft hd hf
  | cornerRight => cases hp; exact ofDeg_cornerRight hd hf
  | middle => cases hp; exact ofDeg_middle hd hf
  | lowRight => cases hp; exact ofDeg_lowRight hd hf
  | highLeft => cases hp; exact ofDeg_highLeft hd hf
  | sideLeft => obtain ⟨_, _, h, rfl⟩ := hp; exact ofDeg_sideLeft hd h hf
  | lowLeft => obtain ⟨_, _, h, rfl⟩ := hp; exact ofDeg_lowLeft hd h hf
  | sideRight => obtain ⟨_, _, h, rfl⟩ := hp; exact ofDeg_sideRight hd h hf
  | highRight => obtain ⟨_, _, h, rfl⟩ := hp; exact ofDeg_highRight hd h hf

/-- **The flips of the excursions at rest**: each is made from the degrees that its preparation
gives to those of the row, or undoes such a flip with the same tetrahedron. -/
theorem exists_follows_staticFlips {n : ℕ}
    {D : ℕ → Fin (4 * (n + 1)) → Fin 3 → Fin 3 → G} {T : ℕ → Fin 4 → Fin 4 → G}
    (h : ∀ (m : ℕ) f, (staticFlips n)[m]? = some f → IsFlipDegree f (D m) (D (m + 1)) (T m))
    {m : ℕ} {s : RestKind n} {back : Bool}
    (hf : (staticFlips n)[m]? = some (restFlip s back)) :
    ∃ D' D'', Follows s.prep (D 0) D' ∧ IsFlipDegree s.flip D' D'' (T m) ∧
      D m = (bif back then D'' else D') ∧ D (m + 1) = (bif back then D' else D'') := by
  obtain ⟨E, hE, k, i, e, hk, hi, hw⟩ := exists_walk_of_walks (staticWalks n) 0
    (fun j g hg => by rw [Nat.zero_add]; exact h j g hg) m _ hf
  rw [Nat.zero_add] at e
  subst e
  obtain ⟨s', rfl⟩ := exists_restKind_of_mem hE
  rcases prep_cases s' with hp | ⟨s₀, hp, hp₀⟩
  · simp only [hp, List.nil_append, List.reverse_singleton, List.map_singleton,
      List.singleton_append] at hi hw
    have h₀ := hw 0 _ rfl
    have h₁ := hw 1 _ rfl
    simp only [Nat.add_zero] at h₀
    have hF : Follows s'.prep (D 0) (D k) := by
      rw [hp]
      exact hk
    rcases i with _ | _ | i
    · obtain ⟨rfl, rfl⟩ := restFlip_injective (s := s) (back := back) (s' := s') (back' := false)
        (Option.some.inj hi).symm
      exact ⟨_, _, hF, h₀, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := restFlip_injective (s := s) (back := back) (s' := s') (back' := true)
        (Option.some.inj hi).symm
      exact ⟨_, _, hF, (h₀.back_tetra h₁).symm ▸ h₀, rfl, h₀.back_eq h₁⟩
    · simp at hi
  · simp only [hp, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.map_cons, List.map_nil, List.cons_append] at hi hw
    have h₀ := hw 0 _ rfl
    have h₁ := hw 1 _ rfl
    have h₂ := hw 2 _ rfl
    have h₃ := hw 3 _ rfl
    simp only [Nat.add_zero] at h₀
    obtain ⟨e₄, t₃, t₂⟩ := walk_two (T := T) h₀ h₁ h₂ h₃
    have hF₀ : Follows s₀.prep (D 0) (D k) := by
      rw [hp₀]
      exact hk
    have hF : Follows s'.prep (D 0) (D (k + 1)) := by
      rw [hp]
      exact ⟨_, _, hk ▸ h₀, rfl⟩
    rcases i with _ | _ | _ | _ | i
    · obtain ⟨rfl, rfl⟩ := restFlip_injective (s := s) (back := back) (s' := s₀) (back' := false)
        (Option.some.inj hi).symm
      exact ⟨_, _, hF₀, h₀, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := restFlip_injective (s := s) (back := back) (s' := s') (back' := false)
        (Option.some.inj hi).symm
      exact ⟨_, _, hF, h₁, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := restFlip_injective (s := s) (back := back) (s' := s') (back' := true)
        (Option.some.inj hi).symm
      exact ⟨_, _, hF, t₂.symm ▸ h₁, rfl, h₁.back_eq h₂⟩
    · obtain ⟨rfl, rfl⟩ := restFlip_injective (s := s) (back := back) (s' := s₀) (back' := true)
        (Option.some.inj hi).symm
      refine ⟨_, _, hF₀, t₃.symm ▸ h₀, h₁.back_eq h₂, e₄⟩
    · simp at hi

end DefectTQFT.BookPage

end
