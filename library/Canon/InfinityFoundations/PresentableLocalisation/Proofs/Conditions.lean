import Canon.InfinityFoundations.PresentableLocalisation.Proofs.CompactGeneration
import Canon.InfinityFoundations.PresentableLocalisation.Proofs.Forward
import Canon.Lemmas.InfinityCat.PresentableGenerators.Detection
import Canon.Lemmas.InfinityCat.PresentableGenerators.Generators

/-!
# The equivalent forms of presentability

Generators of a presentable infinity-category may be taken closed under colimits of diagrams with
fewer than `κ` cells, and then span a small category with these colimits of which it is the
`κ`-filtered cocompletion.  Compact objects detect invertible edges as soon as every object is
some small colimit of them, so filteredness of the generating diagrams may be dropped.

See more: Lurie, *Higher topos theory*, Theorem 5.5.1.1.

## Main results

* `InfinityFoundations.exists_isEquivalentTo_indCategory_cardinalColimits`: the small category
  with colimits.
* `InfinityFoundations.isPresentable_iff_generators`: arbitrary colimits of compact objects.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityFoundations

open InfinityCat

/-- A presentable infinity-category is the `κ`-filtered cocompletion of a small one with colimits
of diagrams with fewer than `κ` cells. -/
theorem exists_isEquivalentTo_indCategory_cardinalColimits {C : SSet.{max u (w + 1)}}
    [C.Quasicategory] (hC : InfinityCat.IsPresentable.{w} C) :
    ∃ (κ : Cardinal.{w}) (hκ : κ.IsRegular) (D : SSet.{w + 1}) (_ : D.Quasicategory)
      (_ : ∀ n, Small.{w} (D.obj n)),
      HasCardinalColimits.{w} κ D ∧
        IsEquivalentTo C (SSet.indCategory D κ hκ : SSet.{w + 1}) := by
  obtain ⟨C', hC'q, i, hi, hC'⟩ := hC.exists_equivalent_succ
  obtain ⟨hcol, hloc, κ, S, hκ, hS, hcpt, hgen⟩ := id hC'
  have := hS
  have hdet : DetectsInvertible S := DetectsInvertible.of_generates fun x => by
    obtain ⟨K, -, p, c, -, hp, hc, rfl⟩ := hgen x
    exact ⟨K, coconeCylinder c, isColimitCocone_of_sset hc,
      fun k => by rw [ι₀_coconeCylinder]; exact hp k⟩
  obtain ⟨G, hG, -, hGcpt, hGclosed, hGgen⟩ :=
    exists_filteredGenerators hcol hloc hκ S hcpt hdet
  obtain ⟨D, hD, hDs, Q, ⟨j, hj, hjG, hGj⟩, hQ, -, -, E, hE⟩ :=
    hC'.exists_isEquivalence_indCategory_of_generators hκ G hG hGcpt fun x => by
      obtain ⟨K, hK, h, hf, hh, hk⟩ := hGgen x
      obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
      rw [← hc, ← ha] at hh
      exact ⟨K, hK, ι₀ ≫ h, c, hf, hk, hh.sset, ha⟩
  refine ⟨κ, hκ, D, hD, hDs, ?_, ?_⟩
  · obtain ⟨g, hg, hge⟩ := exists_isEquivalence_lift hj
    refine hge.hasCardinalColimits fun N hN p => ?_
    let B : Set (C' _⦋0⦌) :=
      {d | ∃ (c : D _⦋0⦌) (e : Edge (j.app _ c) d), InfinityCat.IsInvertibleEdge e}
    -- move the diagram into the generators
    obtain ⟨-, hBq, R, -, hR⟩ := id hge
    obtain ⟨h, x, h₀, hh, hx⟩ := hGclosed N hN (p ≫ R ≫ j) fun k => hjG _
    have hne : AreNaturallyEquivalent (ι₀ ≫ h) (p ≫ (InfinityCat.fullSubcomplex C' B).ι) := by
      have := (hR.comp_left p).comp_right (InfinityCat.fullSubcomplex C' B).ι
      simp only [Category.assoc, Category.comp_id] at this
      rw [h₀]
      rwa [show g ≫ (InfinityCat.fullSubcomplex C' B).ι = j from hg] at this
    obtain ⟨h', h'₀, hh'⟩ := exists_isColimitCocone_of_areNaturallyEquivalent hh hne
    have hxB : x ∈ B := by
      obtain ⟨d, ⟨m⟩⟩ := hGj x hx
      exact ⟨d, exists_isInvertibleEdge_of_iso m.symm⟩
    obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq
      (p := p ≫ (InfinityCat.fullSubcomplex C' B).ι) h' x h'₀ hh'.1
    rw [← hc, ← ha] at hh'
    obtain ⟨c', -, -, hc'⟩ := (isFullInclusion_infinityCat_fullSubcomplex B).exists_isColimitCocone
      p hh'.sset (x := ⟨coconeApex c, (vertex_mem_fullSubcomplex_iff _).2 (ha.symm ▸ hxB)⟩) rfl
    exact ⟨c', hc'⟩
  · rw [hQ]
    obtain ⟨-, hY, r, hr₁, hr₂⟩ := id hi
    have hr : InfinityCat.IsEquivalence r := ⟨hY, hi.1, i, hr₂.symm, hr₁.symm⟩
    obtain ⟨hQP, -, F, hF₁, hF₂⟩ := id hE
    have hF : InfinityCat.IsEquivalence F := ⟨hC'q, hQP, E, hF₂.symm, hF₁.symm⟩
    let Z : SSet.{w + 1} := (InfinityCat.fullSubcomplex (SSet.presheaves.{w} D) Q : SSet.{w + 1})
    let a : SSet.uliftFunctor.{w + 1, max u (w + 1)}.obj C ≅ C :=
      NatIso.ofComponents (fun _ => Equiv.ulift.toIso) fun _ => rfl
    let b : SSet.uliftFunctor.{u, w + 1}.obj Z ≅
        SSet.uliftFunctor.{max u (w + 1), w + 1}.obj Z :=
      NatIso.ofComponents (fun _ => (Equiv.ulift.trans Equiv.ulift.symm).toIso) fun _ => rfl
    have : SSet.Quasicategory Z := hQP
    exact ⟨a.hom ≫ r ≫ SSet.uliftFunctor.{u, w + 1}.map F ≫ b.hom,
      (isEquivalence_of_isIso a.hom).comp (hr.comp
        ((CatTransfer.isEquivalence_uliftMap hF).comp (isEquivalence_of_isIso b.hom)))⟩

/-- Presentability does not need the diagrams of compact generators to be filtered. -/
theorem isPresentable_iff_generators {C : SSet.{u}} [C.Quasicategory] :
    InfinityCat.IsPresentable.{w} C ↔ SSet.IsPresentable.{w} C := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hcol, hloc, κ, S, hκ, hS, hcpt, hgen⟩ := h
    refine ⟨inferInstance, hcol, hloc, κ, S, hκ, hS, hcpt, fun x => ?_⟩
    obtain ⟨K, hK, p, c, -, hp, hc, hx⟩ := hgen x
    exact ⟨K, hK, p, c, hp, hc, hx⟩
  · obtain ⟨κ, S, hκ, hS, hcpt, hdet⟩ := InfinityCat.IsPresentable.exists_detecting h
    exact isPresentableCategory_of_detecting h.2.1 h.2.2.1 hκ S hcpt hdet

end InfinityFoundations
