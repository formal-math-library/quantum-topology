import Canon.FiniteTypeFoundations.JacobiCategory.TopSubstantialSpace

/-!
# Top-substantial Jacobi diagrams

The top-substantial series from `g` to `f` are the morphisms `g → f` of the category of
top-substantial Jacobi diagrams of Cheptea, Habiro and Massuyeau. They compose by gluing the
colours in the middle and are tensored by juxtaposition. Here `Sum.inl i` is the colour `(i+1)⁺`
and `Sum.inr j` the colour `(j+1)⁻`.

## Main definitions

* `TsA.comp`, `TsA.id`, `TsA.tensor`: composition, identities and tensor product.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

universe u

variable {k : Type u} [CommRing k] {C C' S : Type}

namespace DiagramSpace

theorem isSubstantial_glue {V W L M : Type} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
    {c : L → C ⊕ S} {d : M → C' ⊕ S} {G : Diagram V L} {H : Diagram W M}
    (hG : IsSubstantial (Set.range Sum.inr) G c) (hH : IsSubstantial (Set.range Sum.inl) H d)
    (φ : ColourBijection c d) :
    IsSubstantial (Set.range Sum.inr)
      ((G.sum H).glue φ.matching ((G.sum H).glueValid_of_involutive φ.matching_matching))
      φ.colour := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
  rcases x with a | b₁
  · exact Sum.inr_ne_inl hp
  rcases y with a | b₂
  · exact Sum.inr_ne_inl hq
  have hend : (G.sum H).glueEnd φ.matching (Sum.inr (Sum.inr b₁)) = Sum.inr (Sum.inr b₂) := by
    have h := congrArg (Diagram.glueIncl φ.matching) hxy
    rwa [Diagram.glueIncl_glue_pair] at h
  have hfix : Diagram.legMap φ.matching (Sum.inr (Sum.inr b₁) : HalfEdge (V ⊕ W) (L ⊕ M)) =
      Sum.inr (Sum.inr b₁) := congrArg Sum.inr hx
  have hinl : ∀ b : M, φ.matching (Sum.inr b) = Sum.inr b → d b ∈ Set.range Sum.inl := by
    intro b hb
    rcases hd : d b with z | z
    · exact ⟨z, rfl⟩
    · exact absurd (by simp [hd]) (φ.not_isRight_of_inr hb)
  have hbnd : ∀ z : HalfEdge (V ⊕ W) (L ⊕ M), Diagram.legMap φ.matching z = z →
      z ≠ Sum.inr (Sum.inr b₁) → (G.sum H).Joined φ.matching (Sum.inr (Sum.inr b₁)) z →
      z = Sum.inr (Sum.inr b₂) := fun z hz hne hj => by
    rw [← hend, (G.sum H).glueEnd_eq_of_joined φ.matching_matching hfix hz hne hj]
  have hpair : (G.sum H).pair (Sum.inr (Sum.inr b₁)) =
      Diagram.sumEquiv V W L M (Sum.inr (H.pair (Sum.inr b₁))) := by
    rw [← Diagram.sum_pair_inr]
    rfl
  have hj : (G.sum H).Joined φ.matching (Sum.inr (Sum.inr b₁))
      (Diagram.sumEquiv V W L M (Sum.inr (H.pair (Sum.inr b₁)))) :=
    Diagram.Joined.of_pair_eq hpair
  rcases hb : H.pair (Sum.inr b₁) with ⟨w, i⟩ | b
  · rw [hb, Diagram.sumEquiv_inr_inl] at hj
    exact Sum.inl_ne_inr (hbnd _ rfl Sum.inl_ne_inr hj)
  rw [hb, Diagram.sumEquiv_inr_inr] at hj
  by_cases hgl : (d b).isRight
  · have hm : φ.matching (Sum.inr b) = Sum.inl (φ.1.symm ⟨b, hgl⟩).1 := by
      simp [ColourBijection.matching, hgl]
    have ha : c (φ.1.symm ⟨b, hgl⟩).1 ∈ Set.range Sum.inr := by
      obtain ⟨z, hz⟩ := Sum.isRight_iff.mp (φ.1.symm ⟨b, hgl⟩).2
      exact ⟨z, hz.symm⟩
    generalize (φ.1.symm ⟨b, hgl⟩).1 = a at hm ha
    have hja : (G.sum H).Joined φ.matching (Sum.inr (Sum.inr b₁))
        (Diagram.sumEquiv V W L M (Sum.inl (G.pair (Sum.inr a)))) := by
      refine hj.trans ((Diagram.Joined.legMap _ _ _).trans ?_)
      refine Diagram.Joined.of_pair_eq ?_
      rw [← Diagram.sum_pair_inl]
      exact congrArg (G.sum H).pair (congrArg Sum.inr hm)
    rcases hga : G.pair (Sum.inr a) with ⟨v, i⟩ | a'
    · rw [hga, Diagram.sumEquiv_inl_inl] at hja
      exact Sum.inl_ne_inr (hbnd _ rfl Sum.inl_ne_inr hja)
    · rw [hga, Diagram.sumEquiv_inl_inr] at hja
      have ha' : ¬ (c a').isRight := fun h => by
        obtain ⟨z, hz⟩ := Sum.isRight_iff.mp h
        exact hG a a' hga ⟨ha, ⟨z, hz.symm⟩⟩
      have := hbnd _ (by simp [Diagram.legMap, ColourBijection.matching, ha']) (by simp) hja
      simp at this
  · have hne : b ≠ b₁ := fun h => H.pair_ne (Sum.inr b₁) (hb.trans (congrArg Sum.inr h))
    have := hbnd _ (by simp [Diagram.legMap, ColourBijection.matching, hgl]) (by simpa using hne) hj
    simp only [Sum.inr.injEq] at this
    exact hH b₁ b hb ⟨hinl b₁ hx, this ▸ hinl b₂ hy⟩

theorem pairing_mem_substantialPart {x : DiagramSpace k (C ⊕ S)} {y : DiagramSpace k (C' ⊕ S)}
    (hx : x ∈ substantialPart k (Set.range Sum.inr))
    (hy : y ∈ substantialPart k (Set.range Sum.inl)) :
    pairing k C C' S x y ∈ substantialPart k (Set.range Sum.inr) := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, m, G, c, hG, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨n', m', H, d, hH, rfl⟩ := hy
      rw [pairing_of_of]
      exact Submodule.sum_mem _ fun φ _ => Submodule.smul_mem _ _
        (of_mem_substantialPart (isSubstantial_glue hG hH φ))
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r ha

end DiagramSpace

namespace JacobiSeries

theorem pairing_mem_substantial {x : JacobiSeries k (C ⊕ S)} {y : JacobiSeries k (C' ⊕ S)}
    (hx : x ∈ substantial k (Set.range Sum.inr)) (hy : y ∈ substantial k (Set.range Sum.inl)) :
    pairing k C C' S x y ∈ substantial k (Set.range Sum.inr) := by
  rw [mem_substantial] at hx hy ⊢
  intro n
  rw [component_pairing]
  exact DiagramSpace.degreeProj_mem_substantialPart (Submodule.sum_mem _ fun i _ =>
    Submodule.sum_mem _ fun j _ => DiagramSpace.pairing_mem_substantialPart (hx i) (hy j)) n

end JacobiSeries

namespace TsA

variable {g f h : ℕ}

/-- A product of two top-substantial series is top-substantial. -/
theorem mul_mem {x y : JacobiSeries k (Fin g ⊕ Fin f)} (hx : x ∈ topSubstantial k g f)
    (hy : y ∈ topSubstantial k g f) : x * y ∈ topSubstantial k g f :=
  JacobiSeries.mul_mem_substantial hx hy

/-- The exponential of a top-substantial series is top-substantial. -/
theorem exp_mem [Algebra ℚ k] {x : JacobiSeries k (Fin g ⊕ Fin f)}
    (hx : x ∈ topSubstantial k g f) : GradedCompletion.exp x ∈ topSubstantial k g f :=
  JacobiSeries.exp_mem_substantial hx

/-- Renumbering the top colours among themselves and the bottom ones among themselves keeps the
series top-substantial. -/
theorem recolour_mem {g' f' : ℕ} (u : Fin g → Fin g') (v : Fin f → Fin f') (x : TsA k g f) :
    JacobiSeries.recolour k (Sum.map u v) x.1 ∈ topSubstantial k g' f' :=
  JacobiSeries.recolour_mem_substantial _ (by rintro (a | a) ⟨b, hb⟩ <;> simp_all) x.2

/-- Struts with a bottom end for each colour make a top-substantial series. -/
theorem ofHomogeneous_struts_mem (u : Fin f → Fin g ⊕ Fin f)
    (hu : ∑ i, DiagramSpace.strut k (u i) (Sum.inr i) ∈
      DiagramSpace.degreePart k (Fin g ⊕ Fin f) 1) :
    GradedCompletion.ofHomogeneous (DiagramSpace.degreePart k (Fin g ⊕ Fin f)) 1 ⟨_, hu⟩ ∈
      topSubstantial k g f :=
  JacobiSeries.ofHomogeneous_mem_substantial 1
    (Submodule.sum_mem _ fun _ _ => DiagramSpace.strut_mem_substantialPart (by simp))

/-- Gluing top-substantial series in their middle colours gives a top-substantial series. -/
theorem recolour_pairing_mem {x : JacobiSeries k (Fin g ⊕ Fin f)}
    {y : JacobiSeries k (Fin h ⊕ Fin g)} (hx : x ∈ topSubstantial k g f)
    (hy : y ∈ topSubstantial k h g) :
    JacobiSeries.recolour k Sum.swap (JacobiSeries.pairing k (Fin f) (Fin h) (Fin g)
      (JacobiSeries.recolour k Sum.swap x) y) ∈ topSubstantial k h f :=
  JacobiSeries.recolour_mem_substantial _ (by rintro (a | a) ⟨b, hb⟩ <;> simp_all)
    (JacobiSeries.pairing_mem_substantial
      (JacobiSeries.recolour_mem_substantial _ (by rintro (a | a) ⟨b, hb⟩ <;> simp_all) hx) hy)

/-- The composite `x ∘ y` of `x : g → f` and `y : h → g` in `ᵗˢA`: the sum of all ways of gluing,
for every `i`, the `i⁺`-coloured legs of `x` bijectively to the `i⁻`-coloured legs of `y`,
extended bilinearly and continuously to the series. It has the colours `i⁺` of `y` and `j⁻`
of `x`.

See more: chm-functorial-lmo-invariant p.21
Convention: `x ∘ y` means `x` after `y`, as in the source. -/
def comp (x : TsA k g f) (y : TsA k h g) : TsA k h f :=
  ⟨JacobiSeries.recolour k Sum.swap (JacobiSeries.pairing k (Fin f) (Fin h) (Fin g)
      (JacobiSeries.recolour k Sum.swap x.1) y.1),
    recolour_pairing_mem x.2 y.2⟩

variable (k)

/-- The identity of `g` in `ᵗˢA`: the exponential, for disjoint union, of the sum over `i` of the
strut with ends `i⁺` and `i⁻`.

See more: chm-functorial-lmo-invariant p.21
Convention: the coefficients contain the rational numbers. -/
def id [Algebra ℚ k] (g : ℕ) : TsA k g g :=
  ⟨GradedCompletion.exp (GradedCompletion.ofHomogeneous (DiagramSpace.degreePart k
      (Fin g ⊕ Fin g)) 1 ⟨∑ i : Fin g, DiagramSpace.strut k (Sum.inl i) (Sum.inr i),
        Submodule.sum_mem (DiagramSpace.degreePart k (Fin g ⊕ Fin g) 1) fun _ _ =>
          DiagramSpace.strut_mem_degreePart _ _⟩),
    exp_mem (ofHomogeneous_struts_mem Sum.inl _)⟩

variable {k} {g' f' : ℕ}

/-- The tensor product in `ᵗˢA`: the disjoint union of the two series, after the colours `i⁺` and
`j⁻` of the second have been shifted to `(g + i)⁺` and `(f + j)⁻`.

See more: chm-functorial-lmo-invariant p.21
Convention: on objects it is the sum of integers; the first factor keeps its numbers. -/
def tensor (x : TsA k g f) (y : TsA k g' f') : TsA k (g + g') (f + f') :=
  ⟨JacobiSeries.recolour k (Sum.map (Fin.castAdd g') (Fin.castAdd f')) x.1 *
      JacobiSeries.recolour k (Sum.map (Fin.natAdd g) (Fin.natAdd f)) y.1,
    mul_mem (recolour_mem _ _ x) (recolour_mem _ _ y)⟩

end TsA

end FiniteTypeFoundations

end
