/-
Every piece is a translate of one of enough standard pieces.
-/
import Canon.Lemmas.Bordism.Dagger
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Standardise
import Canon.Lemmas.BordismPresentation.Presentation.Rules.Translate

/-!
# Translations to standard pieces

Births on diffeomorphic surfaces are translates of each other, as are pieces of index one on
diffeomorphic surfaces with corresponding components of feet; indices three and two follow by
reversal.  So a family of pieces which has, for every surface, a birth and a death, and for every
surface and two of its points, pieces of index one and two with feet in the components of these
points, has a translate of every piece.

## Main results

* `BordismPresentation.Surgery.exists_isTranslate_one`,
  `BordismPresentation.Surgery.exists_isTranslate_zero`: the translations.
* `BordismPresentation.Surgery.exists_translate`: every piece is a translate of a standard one.
-/

open scoped Manifold ContDiff unitInterval
open CategoryTheory BordismB
open BordismPresentation.Generation BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

variable {L M L' M' : ClosedOrientedManifold 2}

/-- Conjugation of the reversed classes gives conjugation of the classes. -/
theorem comm_of_reverse {x : L ⟶ M} {x' : L' ⟶ M'}
    {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier} {hf : L.orientation.Preserves L'.orientation f}
    {g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier} {hg : M.orientation.Preserves M'.orientation g}
    (h : CategoryStruct.comp (X := M) (Y := L) (Z := L') (Hom.reverse x) (Hom.ofDiffeo f hf) =
      CategoryStruct.comp (X := M) (Y := M') (Z := L') (Hom.ofDiffeo g hg) (Hom.reverse x')) :
    x ≫ Hom.ofDiffeo g hg = Hom.ofDiffeo f hf ≫ x' := by
  have h' : (Hom.ofDiffeo f.symm (preserves_symm f hf) : L' ⟶ L) ≫ x =
      x' ≫ (Hom.ofDiffeo g.symm (preserves_symm g hg) : M' ⟶ M) := by
    have e := congrArg (fun z : Hom M L' => Hom.reverse z) h
    simp only [Hom.reverse_comp_eq, Hom.reverse_reverse, Hom.reverse_ofDiffeo] at e
    exact e
  exact ((ClosedOrientedManifold.isoOfDiffeo g hg).eq_comp_inv.1
    (((ClosedOrientedManifold.isoOfDiffeo f hf).inv_comp_eq).1 h' |>.trans
      (Category.assoc _ _ _).symm)).trans rfl

/-- Pieces of index one with feet in corresponding components are translates, by a map of the
incoming surfaces which carries the centres of the feet to those of the other. -/
theorem exists_isTranslate_one_centres {x : L ⟶ M} {y : L' ⟶ M'} {γ : C(Circle, M.carrier)}
    {γ' : C(Circle, M'.carrier)} (hx : IsBelt x γ) (hy : IsBelt y γ') {W : BordismB L M}
    {W' : BordismB L' M'} {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier}
    {d' : Bool → EuclideanSpace ℝ (Fin 2) → L'.carrier} (hxW : x = Hom.mk W)
    (hW : IsBeltAt W d γ) (hyW : y = Hom.mk W') (hW' : IsBeltAt W' d' γ')
    (f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier) (hf : L.orientation.Preserves L'.orientation f)
    (hcomp : ∀ i, d' i 0 ∈ connectedComponent (f (d i 0))) :
    ∃ a ha g hg, (Piece.one γ hx).IsTranslate a ha g hg (Piece.one γ' hy) ∧
      ∀ i, a (d i 0) = d' i 0 := by
  obtain ⟨a, ha, b, hb, e, hγ, hd⟩ := hW.exists_eq_comp hW' f hf hcomp
  refine ⟨a, ha, b.symm, preserves_symm b hb, ⟨?_, rfl, .none, .some ?_⟩, hd⟩
  · rw [hxW, hyW, e]
    exact (ClosedOrientedManifold.isoOfDiffeo b hb).comp_inv_eq.2 (Category.assoc _ _ _).symm
  · have h := hγ.symm.map (b.symm.toHomeomorph : C(M.carrier, M'.carrier))
    rwa [← ContinuousMap.comp_assoc, show (b.symm.toHomeomorph : C(M.carrier, M'.carrier)).comp
      (b.toHomeomorph : C(M'.carrier, M.carrier)) = ContinuousMap.id _ from
        ContinuousMap.ext b.symm_apply_apply, ContinuousMap.id_comp] at h

/-- Pieces of index one with feet in corresponding components are translates. -/
theorem exists_isTranslate_one {x : L ⟶ M} {y : L' ⟶ M'} {γ : C(Circle, M.carrier)}
    {γ' : C(Circle, M'.carrier)} (hx : IsBelt x γ) (hy : IsBelt y γ') {W : BordismB L M}
    {W' : BordismB L' M'} {d : Bool → EuclideanSpace ℝ (Fin 2) → L.carrier}
    {d' : Bool → EuclideanSpace ℝ (Fin 2) → L'.carrier} (hxW : x = Hom.mk W)
    (hW : IsBeltAt W d γ) (hyW : y = Hom.mk W') (hW' : IsBeltAt W' d' γ')
    (f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier) (hf : L.orientation.Preserves L'.orientation f)
    (hcomp : ∀ i, d' i 0 ∈ connectedComponent (f (d i 0))) :
    ∃ a ha g hg, (Piece.one γ hx).IsTranslate a ha g hg (Piece.one γ' hy) :=
  let ⟨a, ha, g, hg, h, _⟩ := exists_isTranslate_one_centres hx hy hxW hW hyW hW' f hf hcomp
  ⟨a, ha, g, hg, h⟩

/-- Births on diffeomorphic surfaces are translates. -/
theorem exists_isTranslate_zero {x : L ⟶ M} {y : L' ⟶ M'} (hx : IsBirth x) (hy : IsBirth y)
    (f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier) (hf : L.orientation.Preserves L'.orientation f) :
    ∃ g hg, (Piece.zero hx).IsTranslate f hf g hg (Piece.zero hy) := by
  obtain ⟨W, rfl, hW⟩ := hx
  obtain ⟨W', rfl, hW'⟩ := hy
  obtain ⟨q, ⟨g, hg, rfl⟩, e⟩ := exists_eq_comp_of_isZeroHandle W
    ((W'.relabelOut (Diffeomorph.refl (𝓡 2) M'.carrier ∞) (preserves_refl M')).relabelIn f hf)
    hW (hW'.relabel f hf _ _)
  refine ⟨g, hg, ⟨?_, rfl, .none, .none⟩⟩
  rw [← e, ← Hom.ofDiffeo_comp_mk, ← Hom.mk_comp_ofDiffeo, Hom.ofDiffeo_refl]
  exact congrArg (fun z : L' ⟶ M' => (Hom.ofDiffeo f hf : L ⟶ L') ≫ z)
    (Category.comp_id (X := L') (Y := M') (Hom.mk W'))

universe w w'

variable {ι : Type w} {Z : ι → ClosedOrientedManifold 2} {Cell : Type w'} {src tgt : Cell → ι}
  {cls : ∀ c, Z (src c) ⟶ Z (tgt c)}

/-- **Every piece is a translate of a standard one**, when every surface has a standard birth and
death and every two points of a surface have standard pieces of index one and two with feet in
their components. -/
theorem exists_translate (piece : ∀ c, Piece (cls c))
    (h0 : ∀ L : ClosedOrientedManifold 2, ∃ c, (piece c).index = 0 ∧
      ∃ f : (Z (src c)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier,
        (Z (src c)).orientation.Preserves L.orientation f)
    (h1 : ∀ (L : ClosedOrientedManifold 2) (u v : L.carrier), ∃ c W d γ,
      cls c = Hom.mk W ∧ IsBeltAt W d γ ∧ (piece c).outCircle = some γ ∧
      ∃ f : (Z (src c)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier,
        (Z (src c)).orientation.Preserves L.orientation f ∧
        ((u ∈ connectedComponent (f (d false 0)) ∧ v ∈ connectedComponent (f (d true 0))) ∨
          (v ∈ connectedComponent (f (d false 0)) ∧ u ∈ connectedComponent (f (d true 0)))))
    (h2 : ∀ (M : ClosedOrientedManifold 2) (u v : M.carrier), ∃ c W d γ,
      (Hom.reverse (cls c) : Z (tgt c) ⟶ Z (src c)) = Hom.mk W ∧ IsBeltAt W d γ ∧
      (piece c).inCircle = some γ ∧
      ∃ f : (Z (tgt c)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier,
        (Z (tgt c)).orientation.Preserves M.orientation f ∧
        ((u ∈ connectedComponent (f (d false 0)) ∧ v ∈ connectedComponent (f (d true 0))) ∨
          (v ∈ connectedComponent (f (d false 0)) ∧ u ∈ connectedComponent (f (d true 0)))))
    (h3 : ∀ M : ClosedOrientedManifold 2, ∃ c, (piece c).index = 3 ∧
      ∃ f : (Z (tgt c)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier,
        (Z (tgt c)).orientation.Preserves M.orientation f)
    {x : L ⟶ M} (p : Piece x) :
    ∃ (c : Cell) (f : (Z (src c)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier)
      (hf : (Z (src c)).orientation.Preserves L.orientation f)
      (g : (Z (tgt c)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier)
      (hg : (Z (tgt c)).orientation.Preserves M.orientation g),
      (piece c).IsTranslate f hf g hg p := by
  cases p with
  | zero hp =>
    obtain ⟨c, hc, f, hf⟩ := h0 L
    refine ⟨c, f, hf, ?_⟩
    cases hq : piece c <;> rw [hq] at hc <;> try simp [Piece.index] at hc
    exact exists_isTranslate_zero _ hp f hf
  | one γ' hp =>
    obtain ⟨W', d', hxW, hW'⟩ := exists_isBeltAt hp
    obtain ⟨c, W, d, γ, hcW, hW, hc, f, hf, hcomp⟩ := h1 L (d' false 0) (d' true 0)
    refine ⟨c, ?_⟩
    cases hq : piece c <;> rw [hq] at hc <;> simp [Piece.outCircle] at hc
    subst hc
    rcases hcomp with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact exists_isTranslate_one _ hp hcW hW hxW hW' f hf (Bool.forall_bool.2 ⟨hu, hv⟩)
    · exact exists_isTranslate_one _ hp hcW hW.swap hxW hW' f hf (Bool.forall_bool.2 ⟨hu, hv⟩)
  | two γ' hp =>
    obtain ⟨W', d', hxW, hW'⟩ := exists_isBeltAt hp
    obtain ⟨c, W, d, γ, hcW, hW, hc, f, hf, hcomp⟩ := h2 M (d' false 0) (d' true 0)
    refine ⟨c, ?_⟩
    cases hq : piece c <;> rw [hq] at hc <;> simp [Piece.inCircle] at hc
    subst hc
    rename_i γ hb
    obtain ⟨a, ha, g, hg, h⟩ : ∃ a ha g hg,
        (Piece.one γ hb).IsTranslate a ha g hg (Piece.one γ' hp) := by
      rcases hcomp with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact exists_isTranslate_one _ hp hcW hW hxW hW' f hf (Bool.forall_bool.2 ⟨hu, hv⟩)
      · exact exists_isTranslate_one _ hp hcW hW.swap hxW hW' f hf (Bool.forall_bool.2 ⟨hu, hv⟩)
    exact ⟨g, hg, a, ha, ⟨comm_of_reverse h.comm, rfl, h.outCircle, .none⟩⟩
  | three hp =>
    obtain ⟨c, hc, f, hf⟩ := h3 M
    refine ⟨c, ?_⟩
    cases hq : piece c <;> rw [hq] at hc <;> try simp [Piece.index] at hc
    rename_i hb
    obtain ⟨g, hg, h⟩ := exists_isTranslate_zero hb hp f hf
    exact ⟨g, hg, f, hf, ⟨comm_of_reverse h.comm, rfl, .none, .none⟩⟩

end BordismPresentation.Surgery
