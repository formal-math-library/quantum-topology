/-
The canonical truncations of the total complexes of sections.
-/
import Canon.Lemmas.ComparisonTheorems.DeligneWeights.KernelSections
import Canon.Lemmas.ComparisonTheorems.DeligneWeights.SectionComplex

/-!
# The canonical truncations of the total complexes of sections

A section belongs to the truncation when it is killed by the differential in the last degree and
zero in the higher ones.  So the truncations are subcomplexes.
-/

open AlgebraicTopology CategoryTheory Limits Opposite TopCat TopologicalSpace

set_option backward.isDefEq.respectTransparency false

noncomputable section

attribute [local instance] Module.Grassmannian.classicalTopology

namespace FurtherNotions

open Godement

namespace CompactifiedHypercovering

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {r : ℕ}
  {H : CompactifiedHypercovering X r} {G : ∀ p, ℕ → Coefficients (H.level p)}
  {d : ∀ p b, G p b ⟶ G p (b + 1)} {f : ∀ p hp j b, G ⟨p, Nat.lt_of_succ_lt hp⟩ b ⟶
    (Presheaf.pushforward _ (H.levelFace p hp j)).obj (G ⟨p + 1, hp⟩ b)} {v : Sections G} {m : ℤ}

/-- The truncation in terms of the differential. -/
theorem mem_sectionTruncation_iff : v ∈ sectionTruncation d m ↔
    ∀ (p : Fin (r + 1)) (a b : ℕ), ((b : ℤ) = m + (p : ℕ) → innerCoboundary d v p a (b + 1) = 0) ∧
      (m + (p : ℕ) < b → v p a b = 0) := by
  simp only [sectionTruncation, Submodule.mem_pi, Set.mem_univ, forall_const]
  refine forall₃_congr fun p a b => ?_
  split_ifs with h1 h2
  · exact iff_of_true trivial ⟨fun h => absurd h h1.ne, fun h => absurd h h1.asymm⟩
  · rw [mem_range_kernel_iff]
    exact ⟨fun h => ⟨fun _ => h, fun h' => absurd h' (h2.symm ▸ lt_irrefl _)⟩, fun h => h.1 h2⟩
  · exact ⟨fun h => ⟨fun h' => absurd h' h2, fun _ => h⟩,
      fun h => h.2 (lt_of_le_of_ne (not_lt.1 h1) (Ne.symm h2))⟩

/-- The differentials of the canonical resolutions give zero where the sections of the same `p` and
`b` are zero. -/
lemma outerCoboundary_eq_zero {p : Fin (r + 1)} {a b : ℕ} (h : ∀ a, v p a b = 0) :
    outerCoboundary v p a b = 0 := by
  match a with
  | 0 => rfl
  | a + 1 =>
    exact (congrArg (((differential (a + 1)).app (G p b)).app (op ⊤)).hom (h a)).trans (map_zero _)

/-- The differential of a zero section is zero. -/
lemma innerCoboundary_succ_eq_zero {p : Fin (r + 1)} {a b : ℕ} (h : v p a b = 0) :
    innerCoboundary d v p a (b + 1) = 0 :=
  (congrArg (((power (a + 1)).map (d p b)).app (op ⊤)).hom h).trans (map_zero _)

/-- The pull-backs along the faces give zero where the section of the level before is zero. -/
lemma levelCoboundary_eq_zero {p : Fin (r + 1)} {a b : ℕ}
    (h : ∀ (p' : ℕ) (hp : p' + 1 < r + 1), p = ⟨p' + 1, hp⟩ →
      v ⟨p', Nat.lt_of_succ_lt hp⟩ a b = 0) : levelCoboundary f v p a b = 0 := by
  obtain ⟨p, hp⟩ := p
  match p with
  | 0 => rfl
  | p + 1 =>
    rw [levelCoboundary_succ, h p hp rfl]
    exact Finset.sum_eq_zero fun j _ => (congrArg _ (map_zero _)).trans (smul_zero _)

/-- The truncations are subcomplexes. -/
theorem totalCoboundary_mem_sectionTruncation (hd : ∀ p b, d p b ≫ d p (b + 1) = 0)
    (hf : ∀ p hp j b, f p hp j b ≫
      (Presheaf.pushforward _ (H.levelFace p hp j)).map (d ⟨p + 1, hp⟩ b) =
        d ⟨p, Nat.lt_of_succ_lt hp⟩ b ≫ f p hp j (b + 1))
    (hv : v ∈ sectionTruncation d m) : totalCoboundary d f v ∈ sectionTruncation d m := by
  rw [mem_sectionTruncation_iff] at hv ⊢
  refine fun p a b => ⟨fun h => ?_, fun h => ?_⟩
  · rw [innerCoboundary_total, innerCoboundary_innerCoboundary v hd,
      innerCoboundary_outerCoboundary, innerCoboundary_levelCoboundary v hf,
      outerCoboundary_eq_zero fun a => (hv p a b).1 h,
      levelCoboundary_eq_zero fun p' hp e => innerCoboundary_succ_eq_zero ((hv _ a b).2 ?_)]
    · simp
    · subst e
      push_cast at h ⊢
      omega
  · rw [totalCoboundary_apply, outerCoboundary_eq_zero fun a => (hv p a b).2 h,
      levelCoboundary_eq_zero fun p' hp e => (hv _ a b).2 ?_]
    · match b with
      | 0 => exact (by simp : (0 : ((power (a + 1)).obj (G p 0)).obj (op ⊤)) +
          (-1 : ℚ) ^ 0 • 0 + (-1 : ℚ) ^ (a + 0) • 0 = 0)
      | b + 1 =>
        have h0 : innerCoboundary d v p a (b + 1) = 0 := by
          have h1 : m + (p : ℕ) ≤ b := Int.lt_add_one_iff.1 (by exact_mod_cast h)
          rcases h1.eq_or_lt with h' | h'
          · exact (hv p a b).1 h'.symm
          · exact innerCoboundary_succ_eq_zero ((hv p a b).2 h')
        simp [h0]
    · subst e
      push_cast at h ⊢
      omega

/-- The subcomplex `W_m K` of the definition of Deligne's weights. -/
theorem coefficientCoboundary_mem_sectionTruncation (F : TopCat.{0}ᵒᵖ ⥤ ModuleCat.{0} ℚ)
    {v : Sections (H.directImage F)} (hv : v ∈ sectionTruncation (H.directImageDifferential F) m) :
    H.coefficientCoboundary F v ∈ sectionTruncation (H.directImageDifferential F) m :=
  totalCoboundary_mem_sectionTruncation (H.directImageDifferential_comp F)
    (H.directImageFace_differential F) hv

end CompactifiedHypercovering

end FurtherNotions
