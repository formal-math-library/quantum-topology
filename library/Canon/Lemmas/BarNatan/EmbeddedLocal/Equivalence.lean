/-
Forgetting how surfaces lie in the cylinder is an equivalence modulo the local relations.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.ClosedForget
import Canon.Lemmas.BarNatan.EmbeddedLocal.Full
import Canon.Lemmas.BarNatan.EmbeddedLocal.HandleInstance
import Canon.Lemmas.BarNatan.Underlying.Chords
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Existence

/-!
# Embedded and abstract cobordisms modulo the local relations

Modulo the relations `S`, `T` and `4Tu` it makes no difference how a surface lies in the cylinder:
the functor that forgets it is an equivalence of categories.

## Main results

* `RefinedNotions.EmbeddedLocal.bijective_forget_map`: the functor is fully faithful.
* `RefinedNotions.EmbeddedLocal.isEquivalence_forget`: the functor is an equivalence.
-/

open CategoryTheory Set Function FurtherNotions FurtherNotions.AnnularCobordism

noncomputable section

namespace RefinedNotions.EmbeddedLocal

open BarNatan BarNatan.CylinderCobordism BarNatan.EmbeddedCob3 BarNatan.Underlying
open ComparisonTheorems.WehrliEmbedded hiding curve

variable {k : ℕ} {b : Fin k → ℂ} {hb : StrictMono fun i => (b i).arg}

/-- The functor is bijective on the morphisms from `S` to `S'` if a handle on the component of a
point of their boundary is an operator on both sides. -/
theorem bijective_forget_map_of_isHandle {S S' : EmbeddedCob3 (range b)}
    {x : Port (smoothing hb (isSmoothing_of_range_eq rfl S))
      (smoothing hb (isSmoothing_of_range_eq rfl S'))} {p : ℂ × ℝ}
    (hx : ∀ {U}, IsEmbedded S S' U → p ∈ component U (edge hb (isSmoothing_of_range_eq rfl S)
      (isSmoothing_of_range_eq rfl S') x))
    {η : (EmbeddedCob3l.of S ⟶ EmbeddedCob3l.of S') →+ (EmbeddedCob3l.of S ⟶ EmbeddedCob3l.of S')}
    (h : IsHandle S S' p η)
    {H : ((EmbeddedCob3l.forget hb rfl).obj (.of S) ⟶ (EmbeddedCob3l.forget hb rfl).obj (.of S')) →+
      ((EmbeddedCob3l.forget hb rfl).obj (.of S) ⟶ (EmbeddedCob3l.forget hb rfl).obj (.of S'))}
    (hH : ∀ v, (EmbeddedCob3l.forget hb rfl).map (η v) = H ((EmbeddedCob3l.forget hb rfl).map v)) :
    Bijective ((EmbeddedCob3l.forget hb rfl).map :
      (EmbeddedCob3l.of S ⟶ EmbeddedCob3l.of S') → _) := by
  obtain ⟨C, hC, hv⟩ := exists_isCobordism (isSmoothing_of_range_eq rfl S')
    (isSmoothing_of_range_eq rfl S)
  refine bijective_of_isUnderlying (handleTheory h) (G := (EmbeddedCob3l.forget hb rfl).mapAddHom)
    (fun {W X} hW hX => ?_) hH (fun v => ?_) (fun W => hx ⟨W.isCobordism, W.isVertical⟩)
    (fun W _ r hr => ?_) ⟨C, ∅, hC, hv, finite_empty, empty_subset _⟩
  · refine (congrArg _ ((dottedCls_of_dots_eq_empty hW).trans
      (embeddedCls_eq ⟨W.isCobordism, W.isVertical⟩))).trans ?_
    exact EmbeddedCob3l.forget_map_homMk hb rfl hX
  · refine (AddSubgroup.closure_le _).2 ?_ (EmbeddedCob3l.closure_range_homMk S S' ▸
      AddSubgroup.mem_top v)
    rintro _ ⟨f, rfl⟩
    obtain ⟨⟨U, hU, hv⟩, rfl⟩ := Quotient.exists_rep f
    exact AddSubgroup.subset_closure ⟨⟨U, ∅, hU, hv, finite_empty, empty_subset _⟩,
      (dottedCls_of_dots_eq_empty rfl).trans (embeddedCls_eq ⟨hU, hv⟩)⟩
  · obtain ⟨m, f, hf, hfr, -⟩ := h.hasLines ⟨W.isCobordism, W.isVertical⟩ hr isClosed_empty
      (isThin_of_finite finite_empty) (notMem_empty r)
    exact ⟨m, f, hf, hfr⟩

variable (hb) {B : Set ℂ} (hB : range b = B)

/-- The functor is bijective on the morphisms between two smoothings that are not both empty. -/
theorem bijective_forget_map_of_nonempty (S S' : EmbeddedCob3 B)
    (h : Nonempty (Port (smoothing hb (isSmoothing_of_range_eq hB S))
      (smoothing hb (isSmoothing_of_range_eq hB S')))) :
    Bijective ((EmbeddedCob3l.forget hb hB).map :
      (EmbeddedCob3l.of S ⟶ EmbeddedCob3l.of S') → _) := by
  subst hB
  have hS := isSmoothing_of_range_eq (b := b) rfl S
  have hS' := isSmoothing_of_range_eq (b := b) rfl S'
  have hi : ∀ {z : ℂ} {t : ℝ}, t = 0 ∨ t = 1 → (z, t) ∉ interior solidCylinder := fun ht h => by
    rw [interior_solidCylinder] at h
    exact ht.elim h.2.1.ne' h.2.2.ne
  by_cases hn : (curve S).Nonempty
  · obtain ⟨z, hz⟩ := hn
    obtain ⟨m, -⟩ := exists_eq_part hb hS ⟨z, hz, rfl⟩
    obtain ⟨s, hs, hs1⟩ := exists_mem_part hb hS m
    obtain ⟨h, hh⟩ := exists_handleEnd S (subset_of_mem_pieces (part_mem_pieces hb hS m) hs) hs1
    have hx : ∀ {U}, IsEmbedded S S' U → (s, 1) ∈ component U (edge hb hS hS' (m.map id Sum.inl)) :=
      fun hU => part_prod_subset_upper hb hS hU.1 m ⟨hs, rfl⟩
    exact bijective_forget_map_of_isHandle hx (η := Preadditive.leftComp _ h)
      ⟨hs1, hi (Or.inr rfl), fun hU => subset_of_mem_pieces
        (component_edge_mem_pieces hb hS hU.1 _) (hx hU), fun hU he heU => (hh he heU).1 hU⟩
      (H := Preadditive.leftComp _ ((EmbeddedCob3l.forget hb rfl).map h)) fun v =>
        (EmbeddedCob3l.forget hb rfl).map_comp _ _
  · obtain ⟨m⟩ : Nonempty (Fin k ⊕ (smoothing hb hS').Loop) := by
      obtain ⟨i | K | K⟩ := h
      exacts [⟨Sum.inl i⟩, absurd ((exists_mem_part hb hS (Sum.inr K)).imp fun z hz =>
        subset_of_mem_pieces K.2.1 hz.1) hn, ⟨Sum.inr K⟩]
    obtain ⟨s, hs, hs1⟩ := exists_mem_part hb hS' m
    obtain ⟨h, hh⟩ := exists_handleEnd S' (subset_of_mem_pieces (part_mem_pieces hb hS' m) hs) hs1
    have hx : ∀ {U}, IsEmbedded S S' U → (s, 0) ∈ component U (edge hb hS hS' (m.map id Sum.inr)) :=
      fun hU => part_prod_subset_lower hb hS hU.1 m ⟨hs, rfl⟩
    exact bijective_forget_map_of_isHandle hx (η := Preadditive.rightComp _ h)
      ⟨hs1, hi (Or.inl rfl), fun hU => subset_of_mem_pieces
        (component_edge_mem_pieces hb hS hU.1 _) (hx hU), fun hU he heU => (hh he heU).2 hU⟩
      (H := Preadditive.rightComp _ ((EmbeddedCob3l.forget hb rfl).map h)) fun v =>
        (EmbeddedCob3l.forget hb rfl).map_comp _ _

/-- **Forgetting the embedding is fully faithful** modulo the local relations. -/
theorem bijective_forget_map (S S' : EmbeddedCob3 B) : Bijective ((EmbeddedCob3l.forget hb hB).map :
    (EmbeddedCob3l.of S ⟶ EmbeddedCob3l.of S') → _) :=
  bijective_forget_map_of_port hB (bijective_forget_map_of_nonempty hb hB) S S'

/-- **Forgetting the embedding is an equivalence** modulo the local relations. -/
theorem isEquivalence_forget (hn : ∀ i, ‖b i‖ = 1) :
    (EmbeddedCob3l.forget hb hB).IsEquivalence where
  faithful := ⟨fun {S S'} => (bijective_forget_map hb hB S.as S'.as).1⟩
  full := ⟨fun {S S'} => (bijective_forget_map hb hB S.as S'.as).2⟩
  essSurj := ⟨fun O => by
    obtain ⟨S, ⟨i⟩⟩ := (essSurj_forget hb hn hB).mem_essImage (Cob3.of (Cob3l.smoothing O))
    exact ⟨EmbeddedCob3l.of S, ⟨(Free.embedding ℤ (Cob3 k) ⋙ Cob3l.quotient k).mapIso i⟩⟩⟩

end RefinedNotions.EmbeddedLocal

end
