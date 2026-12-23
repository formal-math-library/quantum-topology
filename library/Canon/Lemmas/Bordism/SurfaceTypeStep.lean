/-
The topological type of a two-dimensional bordism: every component is a surface of finite type.
-/
import Canon.Lemmas.Bordism.ElementaryPiece
import Canon.Lemmas.Bordism.Generation
import Canon.Lemmas.Bordism.GenusRank
import Canon.Lemmas.Bordism.GluingHandle
import Canon.Lemmas.Bordism.MorsePeel
import Canon.Lemmas.Bordism.PieceGraph

/-!
# The type of a two-dimensional bordism

Every connected component of a two-dimensional oriented bordism `W` is, as a topological space,
a compact orientable surface of finite type (`Surface.IsOfType`): its genus is the genus
`BordismB.genus W c` read off the maps to the circle, and it has one boundary circle for each
circle of the two ends that lies in it.  This is the classification of compact orientable
surfaces with boundary, in the form: smooth and oriented implies standard.

The proof follows the generation of the bordisms by the critical points of a Morse function:
without critical points the bordism is a mapping cylinder, whose components are annuli; at each
critical point a disc, a cap, a pair of pants or a reversed pair of pants, together with
cylinders, is glued to a bordism with fewer critical points, and the type of a union of typed
surfaces along one circle or along two circles is known (`Surface.IsOfType.union_of_inter_eq_range`,
`Surface.IsOfType.union_of_inter_eq_two_circles`).

## Main results

* `BordismB.IsGluing.isTyped`: the step: gluing an elementary bordism to a typed bordism.
* `BordismB.isTyped`: every component of a two-dimensional bordism has type
  `(genus, number of end circles, 0)`.
* `BordismB.isOfType_carrier`: a connected bordism from the empty manifold to the circle has type
  `(g, 1, 0)`.
* `BordismB.exists_isOfType_of_homeomorph`: a connected space homeomorphic to such a bordism is a
  surface of some genus `g` with one boundary circle, and its classes of maps to the circle form
  a finitely generated group of rank `2 g` (`BordismB.finrank_H1_carrier`).
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold

noncomputable section

namespace BordismB

open Bruschlinsky ClosedOrientedManifold

variable {M N L : ClosedOrientedManifold 1}

/-! ### The step -/

/-- **The step of the classification.**  A gluing of an elementary bordism (a disc, a cap, a
pair of pants or a reversed pair of pants, together with cylinders) with a typed bordism is
typed. -/
theorem IsGluing.isTyped {E : BordismB M L} {W' : BordismB L N} {W : BordismB M N}
    {j₁ : E.carrier → W.carrier} {j₂ : W'.carrier → W.carrier} (h : IsGluing E W' W j₁ j₂)
    {ε₁ ε₂ : ℝ} {pE : E.carrier} (hE : IsElementaryModel ε₁ ε₂ E pE) (hW' : IsTyped W') :
    IsTyped W := by
  obtain ⟨k, hB, hcyl, hshape⟩ := hE.exists_piece
  set uP : ConnectedComponents E.carrier := ConnectedComponents.mk pE with huP
  have hg0 : ∀ u, genus E u = 0 := fun u => hE.isGenusZero.1 genusData u
  have hgen : ∀ c, genus W c + Fintype.card {x // h.compMap x = c} =
      ∑ x with h.compMap x = c, Sum.elim (fun _ => 0) (genus W') x +
        Fintype.card {e : ConnectedComponents L.carrier //
          h.compMap (Sum.inl (E.compOut e)) = c} + 1 := by
    intro c
    have key := genus_glue h (hasGenus E) (hasGenus W') c
    have hfun : Sum.elim (genus E) (genus W') = Sum.elim (fun _ => 0) (genus W') := by
      funext x
      rcases x with u | v
      · exact hg0 u
      · rfl
    rw [hfun] at key
    exact key
  refine IsTyped.of_exists fun c => ?_
  rcases hshape with h0 | ⟨e₀, he₀⟩ | ⟨rfl, e₁, e₂, hne, he⟩
  · -- no circle: the piece is a cap
    rcases graph_of_no_edge E.compOut W'.compIn h.compMap (genus W') (genus W) h.compMap_edge
      h.eqvGen_of_compMap_eq h.compMap_surjective hgen uP (fun u hu => (hcyl u hu).2) h0 c with
      ⟨hP, hv, hg⟩ | ⟨hP, v, hv, hg⟩
    · refine ⟨k, h.isOfType_fibre_of_isOfType_core uP hcyl c ?_⟩
      rw [hg, h.core_eq_of_forall_ne uP c hP hv]
      exact (h.isOfType_image_fibre_left_iff uP).2 hB
    · refine ⟨endCount W' v, h.isOfType_fibre_of_isOfType_core uP hcyl c ?_⟩
      rw [hg, h.core_eq_of_not_mem uP c v hP hv]
      exact (h.isOfType_image_fibre_right_iff v).2 (hW' v)
  · -- one circle: a disc or a pair of pants
    obtain ⟨v, hv, hg⟩ := graph_of_one_edge E.compOut W'.compIn h.compMap (genus W')
      (genus W) h.compMap_edge h.eqvGen_of_compMap_eq h.compMap_surjective hgen uP
      (fun u hu => (hcyl u hu).2) e₀ he₀ c
    by_cases hP : h.compMap (Sum.inl uP) = c
    · obtain ⟨n', hn'⟩ := h.exists_isOfType_core_of_one_circle uP c v e₀ hP hv he₀ (hW' v) hB
      exact ⟨n', h.isOfType_fibre_of_isOfType_core uP hcyl c (hg ▸ hn')⟩
    · refine ⟨endCount W' v, h.isOfType_fibre_of_isOfType_core uP hcyl c ?_⟩
      rw [hg, h.core_eq_of_not_mem uP c v hP hv]
      exact (h.isOfType_image_fibre_right_iff v).2 (hW' v)
  · -- two circles: a reversed pair of pants
    by_cases ht : W'.compIn e₁ = W'.compIn e₂
    · obtain ⟨v, hv, ⟨hP, hv₁, hg⟩ | ⟨hP, hg⟩⟩ := graph_of_two_edges_eq E.compOut W'.compIn
        h.compMap (genus W') (genus W) h.compMap_edge h.eqvGen_of_compMap_eq
        h.compMap_surjective hgen uP (fun u hu => (hcyl u hu).2) e₁ e₂ hne he ht c
      · subst hv₁
        obtain ⟨n', hn'⟩ := h.exists_isOfType_core_of_two_circles uP c e₁ e₂ hne ht hP hv he
          (hW' _) hB
        exact ⟨n', h.isOfType_fibre_of_isOfType_core uP hcyl c (hg ▸ hn')⟩
      · refine ⟨endCount W' v, h.isOfType_fibre_of_isOfType_core uP hcyl c ?_⟩
        rw [hg, h.core_eq_of_not_mem uP c v hP hv]
        exact (h.isOfType_image_fibre_right_iff v).2 (hW' v)
    · rcases graph_of_two_edges_ne E.compOut W'.compIn h.compMap (genus W') (genus W)
        h.compMap_edge h.eqvGen_of_compMap_eq h.compMap_surjective hgen uP
        (fun u hu => (hcyl u hu).2) e₁ e₂ hne he ht c with ⟨hP, hv, hg⟩ | ⟨hP, v, hv, hg⟩
      · obtain ⟨n', hn'⟩ := h.exists_isOfType_core_of_two_components uP c e₁ e₂ ht hP hv he
          (hW' _) (hW' _) hB
        exact ⟨n', h.isOfType_fibre_of_isOfType_core uP hcyl c (hg ▸ hn')⟩
      · refine ⟨endCount W' v, h.isOfType_fibre_of_isOfType_core uP hcyl c ?_⟩
        rw [hg, h.core_eq_of_not_mem uP c v hP hv]
        exact (h.isOfType_image_fibre_right_iff v).2 (hW' v)

/-- The lowest critical point step, with the elementary bordism kept: an adapted Morse function
with `n + 1` critical points and distinct critical values presents the bordism as a gluing of an
elementary bordism with a bordism that carries such a function with `n` critical points. -/
theorem IsMorseOn.exists_isGluing_isElementaryModel {W : BordismB M N} {f : W.carrier → ℝ}
    {a b : ℝ} (h : IsMorseOn W f a b) {n : ℕ} (hn : (criticalSet W f).ncard = n + 1)
    (hinj : InjOn f (criticalSet W f)) :
    ∃ (L : ClosedOrientedManifold 1) (E : BordismB M L) (W' : BordismB L N)
      (j₁ : E.carrier → W.carrier) (j₂ : W'.carrier → W.carrier) (f' : W'.carrier → ℝ) (t : ℝ)
      (ε₁ ε₂ : ℝ) (pE : E.carrier),
      IsGluing E W' W j₁ j₂ ∧ IsElementaryModel ε₁ ε₂ E pE ∧ IsMorseOn W' f' t b ∧
        (criticalSet W' f').ncard = n ∧ InjOn f' (criticalSet W' f') := by
  obtain ⟨X, hX, hcharts⟩ := h.exists_isGradientLike
  have hfin : (criticalSet W f).Finite := h.finite_criticalSet
  have hne : (criticalSet W f).Nonempty := by
    rw [← Set.ncard_pos hfin, hn]
    exact Nat.succ_pos n
  obtain ⟨p, hp, hmin⟩ := Set.exists_min_image (criticalSet W f) f hfin hne
  have hpb : f p < b := (h.mem_Ioo p (h.not_mem_boundary_of_mem_criticalSet hp)).2
  have hTfin : (insert b (f '' (criticalSet W f \ {p}))).Finite :=
    (hfin.subset sdiff_subset).image f |>.insert b
  obtain ⟨m, hm, hmle⟩ := Set.exists_min_image _ id hTfin (Set.insert_nonempty _ _)
  have hpm : f p < m := by
    rcases hm with rfl | ⟨x, ⟨hx, hxp⟩, rfl⟩
    · exact hpb
    · exact lt_of_le_of_ne (hmin x hx) fun heq => hxp (hinj hx hp heq.symm)
  have hmb : m ≤ b := hmle b (Set.mem_insert _ _)
  have hother : ∀ x ∈ criticalSet W f, x ≠ p → m ≤ f x := fun x hx hxp =>
    hmle (f x) (Set.mem_insert_of_mem _ ⟨x, ⟨hx, hxp⟩, rfl⟩)
  set t : ℝ := (f p + m) / 2 with ht
  have hpt : f p < t := by rw [ht]; linarith
  have htm : t < m := by rw [ht]; linarith
  have htb : t < b := htm.trans_le hmb
  obtain ⟨χ, r, ε₁, ε₂, hχ⟩ := hcharts p hp
  have hW : IsElementary W f X χ p a b r ε₁ ε₂ t :=
    { isMorseOn := h
      isGradientLike := hX
      isMorseChart := hχ
      mem_criticalSet := hp
      lt := hpt
      le := htb.le
      eq_of_le := fun x hx hxt => by
        by_contra hxp
        exact absurd (hother x hx hxp) (not_le.2 (hxt.trans_lt htm)) }
  obtain ⟨L, E, F, XE, χE, pE, χ', r', η, ζ, hmodel, hE, hW', hc, hη, hζ, haη, hηt, hH, hdef,
    hatt⟩ := hW.hasModel
  obtain ⟨W', j₁, j₂, f', hglue, hf', hcount, hinj'⟩ :=
    hE.exists_isGluing hW' htb hc hη hζ haη hηt hH hdef hatt
  exact ⟨L, E, W', j₁, j₂, f', t, ε₁, ε₂, pE, hglue, hmodel, hf', hcount n hn, hinj' hinj⟩

/-- A bordism with an adapted Morse function with `n` critical points and pairwise distinct
critical values is typed. -/
theorem IsMorseOn.isTyped {b : ℝ} (n : ℕ) :
    ∀ {M : ClosedOrientedManifold 1} {W : BordismB M N} {f : W.carrier → ℝ} {a : ℝ},
      IsMorseOn W f a b → (criticalSet W f).ncard = n → InjOn f (criticalSet W f) →
      IsTyped W := by
  induction n with
  | zero =>
    intro M W f a h hn _
    obtain ⟨ψ, hψ, e⟩ := h.exists_equiv_ofDiffeo ((Set.ncard_eq_zero h.finite_criticalSet).1 hn)
    exact (isTyped_ofDiffeo ψ hψ).of_equiv (Equiv.symm e)
  | succ n ih =>
    intro M W f a h hn hinj
    obtain ⟨L, E, W', j₁, j₂, f', t, ε₁, ε₂, pE, hglue, hE, hf', hn', hinj'⟩ :=
      h.exists_isGluing_isElementaryModel hn hinj
    exact hglue.isTyped hE (ih hf' hn' hinj')

/-- **Classification of the two-dimensional bordisms up to homeomorphism.**  Every component of
a two-dimensional oriented bordism is a compact orientable surface of finite type, of genus
`BordismB.genus W c`, with one boundary circle for each circle of the two ends in it. -/
theorem isTyped (W : BordismB M N) : IsTyped W := by
  obtain ⟨f, hf⟩ := exists_isMorseOn W
  obtain ⟨f', hf', -, hinj⟩ := hf.exists_injOn
  exact hf'.isTyped _ rfl hinj

/-- A connected two-dimensional bordism from the empty manifold to the circle is a compact
orientable surface with one boundary circle. -/
theorem isOfType_carrier (W : BordismB (ClosedOrientedManifold.empty 1) circle)
    [ConnectedSpace W.carrier] (x : W.carrier) :
    Surface.IsOfType W.carrier (genus W (ConnectedComponents.mk x)) 1 0 := by
  have : ConnectedSpace circle.carrier := connectedSpace_circle
  have hE : IsEmpty (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier) :=
    ⟨fun c => by
      obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe c
      exact isEmptyElim y⟩
  have hfib : (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} : Set W.carrier) = univ :=
    eq_univ_of_forall fun y => Subsingleton.elim _ _
  have hcount : endCount W (ConnectedComponents.mk x) = 1 := by
    obtain ⟨y⟩ : Nonempty circle.carrier := inferInstance
    have hall : ∀ e : ConnectedComponents (ClosedOrientedManifold.empty 1).carrier ⊕
        ConnectedComponents circle.carrier,
        ConnectedComponents.mk (endCircles W e 1) = ConnectedComponents.mk x := fun e =>
      Subsingleton.elim _ _
    have : Unique {e : ConnectedComponents (ClosedOrientedManifold.empty 1).carrier ⊕
        ConnectedComponents circle.carrier //
        ConnectedComponents.mk (endCircles W e 1) = ConnectedComponents.mk x} :=
      { default := ⟨Sum.inr (ConnectedComponents.mk y), hall _⟩
        uniq := fun e => by
          obtain ⟨e | e, he⟩ := e
          · exact (hE.false e).elim
          · exact Subtype.ext (congrArg Sum.inr (Subsingleton.elim _ _)) }
    rw [endCount]
    exact Nat.card_unique
  have h := isTyped W (ConnectedComponents.mk x)
  rw [hcount] at h
  exact h.of_homeomorph ((Homeomorph.setCongr hfib).trans (Homeomorph.Set.univ W.carrier))

/-- **A connected oriented smooth surface with one boundary circle is standard.**  A connected
space homeomorphic to a two-dimensional bordism from the empty manifold to the circle is a
compact orientable surface of some genus `g` with one boundary circle, and its classes of maps
to the circle form a finitely generated abelian group of rank `2 g`. -/
theorem exists_isOfType_of_homeomorph (W : BordismB (ClosedOrientedManifold.empty 1) circle)
    {F : Type*} [TopologicalSpace F] [ConnectedSpace F] (e : W.carrier ≃ₜ F) :
    ∃ g : ℕ, Surface.IsOfType F g 1 0 ∧ Module.Finite ℤ (H1 F) ∧
      Module.finrank ℤ (H1 F) = 2 * g := by
  have : ConnectedSpace W.carrier := e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨y⟩ : Nonempty F := inferInstance
  obtain ⟨hfin, hrank⟩ := finrank_H1_carrier W (e.symm y)
  refine ⟨genus W (ConnectedComponents.mk (e.symm y)),
    (isOfType_carrier W (e.symm y)).of_homeomorph e, ?_, ?_⟩
  · exact Module.Finite.equiv (pullbackEquiv e.symm)
  · rw [← hrank]
    exact (pullbackEquiv e.symm).finrank_eq.symm

end BordismB
