/-
Naturality of values for translations of handles from one translation on each map of the belt.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Translation

/-!
# Naturality from the side of the belt

Let diffeomorphisms of surfaces have values which compose and depend only on the homotopy class.
A translation of handles of index one is determined by its map of the outgoing surfaces, up to an
exchange of two spheres which the handle joins.  So a value of the handle is natural for all
translations as soon as for every outgoing map it is natural for some translation, and the
exchange of the spheres passes it; for index two the same holds from the incoming surfaces.

## Main results

* `BordismPresentation.Surgery.value_eq_or_exchange`: the value of the incoming map.
* `BordismPresentation.Surgery.natural_one_of_exists`,
  `BordismPresentation.Surgery.natural_two_of_exists`: naturality.
-/

open scoped Manifold ContDiff
open CategoryTheory BordismB

noncomputable section

namespace BordismPresentation.Surgery

universe v u w

variable {D : Type u} [Category.{v} D] {ι : Type w} {Z : ι → ClosedOrientedManifold 2}
  {obj : ι → D}
  (map : ∀ ⦃i j : ι⦄ (x : Z i ⟶ Z j), Generation.diffeoClasses 2 x → (obj i ⟶ obj j))

/-- The value of a diffeomorphism. -/
abbrev diffeoValue {i j : ι} (f : (Z i).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z j).carrier)
    (hf : (Z i).orientation.Preserves (Z j).orientation f) : obj i ⟶ obj j :=
  map _ (Generation.diffeoClasses.ofDiffeo f hf)

variable
  (map_id : ∀ i, map (𝟙 (Z i)) ((Generation.diffeoClasses 2).id_mem _) = 𝟙 (obj i))
  (map_comp : ∀ {i j k : ι} {x : Z i ⟶ Z j} {y : Z j ⟶ Z k}
    (hx : Generation.diffeoClasses 2 x) (hy : Generation.diffeoClasses 2 y),
    map (x ≫ y) ((Generation.diffeoClasses 2).comp_mem x y hx hy) = map x hx ≫ map y hy)
  (hhom : ∀ {i j : ι} (f f' : (Z i).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z j).carrier)
    (hf : (Z i).orientation.Preserves (Z j).orientation f)
    (hf' : (Z i).orientation.Preserves (Z j).orientation f'),
    (f.toHomeomorph : C((Z i).carrier, (Z j).carrier)).Homotopic f'.toHomeomorph →
      diffeoValue map f hf = diffeoValue map f' hf')

include map_comp in
/-- The values of composites. -/
theorem diffeoValue_trans {i j k : ι} (f : (Z i).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z j).carrier) (hf)
    (g : (Z j).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z k).carrier) (hg) :
    diffeoValue map f hf ≫ diffeoValue map g hg =
      diffeoValue map (f.trans g) (preserves_trans hf hg) := by
  rw [← map_comp]
  congr 1
  exact ofDiffeo_comp f hf g hg

include map_id hhom in
/-- A diffeomorphism homotopic to the identity has the identity as value. -/
theorem diffeoValue_eq_id {i : ι} (f : (Z i).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z i).carrier) (hf)
    (h : (f.toHomeomorph : C((Z i).carrier, (Z i).carrier)).Homotopic (ContinuousMap.id _)) :
    diffeoValue map f hf = 𝟙 _ :=
  (hhom f (Diffeomorph.refl (𝓡 2) (Z i).carrier ∞) hf (preserves_refl _) h).trans (map_id i)

include map_id map_comp hhom in
/-- The values of diffeomorphisms can be cancelled. -/
theorem diffeoValue_cancel {i j : ι} {X : D} (f : (Z i).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z j).carrier)
    (hf) {a b : obj j ⟶ X} (h : diffeoValue map f hf ≫ a = diffeoValue map f hf ≫ b) : a = b := by
  have e : diffeoValue map f.symm (preserves_symm f hf) ≫ diffeoValue map f hf = 𝟙 _ := by
    rw [diffeoValue_trans map map_comp]
    refine diffeoValue_eq_id map map_id hhom _ _ ?_
    convert ContinuousMap.Homotopic.refl (ContinuousMap.id (Z j).carrier) using 1
    exact ContinuousMap.ext fun z => by simp
  simpa [← Category.assoc, e] using
    congrArg (diffeoValue map f.symm (preserves_symm f hf) ≫ ·) h

include map_comp hhom in
/-- **The value of the incoming map is determined.**  Two translations of a handle of index one
with homotopic outgoing maps have incoming maps of one value, or the second is the first after
any given exchange of the two spheres which hold the feet. -/
theorem value_eq_or_exchange {i j k : ι} {M' : ClosedOrientedManifold 2} {x : Z i ⟶ Z j}
    {x' : Z k ⟶ M'} {γ : C(Circle, (Z j).carrier)} {hp : IsBelt x γ} {q : Piece x'}
    {W : BordismB (Z i) (Z j)} {d : Bool → EuclideanSpace ℝ (Fin 2) → (Z i).carrier}
    (hxW : x = Hom.mk W) (hW : Handle.IsBeltAt W d γ)
    {f f' : (Z i).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z k).carrier}
    {hf : (Z i).orientation.Preserves (Z k).orientation f}
    {hf' : (Z i).orientation.Preserves (Z k).orientation f'}
    {g g' : (Z j).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier}
    {hg : (Z j).orientation.Preserves M'.orientation g}
    {hg' : (Z j).orientation.Preserves M'.orientation g'}
    (h : (Piece.one γ hp).IsTranslate f hf g hg q)
    (h' : (Piece.one γ hp).IsTranslate f' hf' g' hg' q)
    (hgg : (g.toHomeomorph : C((Z j).carrier, M'.carrier)).Homotopic g'.toHomeomorph)
    (P : (obj i ⟶ obj i) → Prop)
    (hexchange : (∀ b, d (!b) 0 ∉ connectedComponent (d b 0) ∧
        Surface.IsOfType (connectedComponent (d b 0)) 0 0 0) →
      ∃ s hs t ht, (Piece.one γ hp).IsTranslate s hs t ht (Piece.one γ hp) ∧
        (t.toHomeomorph : C((Z j).carrier, (Z j).carrier)).Homotopic (ContinuousMap.id _) ∧
        (∃ b, s (d b 0) ∉ connectedComponent (d b 0)) ∧ P (diffeoValue map s hs)) :
    diffeoValue map f' hf' = diffeoValue map f hf ∨
      ∃ u, P u ∧ diffeoValue map f' hf' = u ≫ diffeoValue map f hf := by
  rcases h.homotopic_or_exchange hxW hW h' hgg with hh | ⟨hfeet, hh⟩
  · exact .inl (hhom f f' hf hf' hh).symm
  · obtain ⟨s, hs, t, ht, hst, hti, hmove, hP⟩ := hexchange hfeet
    refine .inr ⟨_, hP, ?_⟩
    rw [diffeoValue_trans map map_comp]
    exact (hhom _ _ _ _ (hh s hs t ht hst hti hmove)).symm

include map_id map_comp hhom in
/-- **Naturality of a handle of index one**, from some translation with each outgoing map and an
exchange of the spheres which the handle joins. -/
theorem natural_one_of_exists {i j k l : ι} {x : Z i ⟶ Z j} {x' : Z k ⟶ Z l}
    {γ : C(Circle, (Z j).carrier)} {hp : IsBelt x γ} {q : Piece x'}
    {W : BordismB (Z i) (Z j)} {d : Bool → EuclideanSpace ℝ (Fin 2) → (Z i).carrier}
    (hxW : x = Hom.mk W) (hW : Handle.IsBeltAt W d γ) {e : obj i ⟶ obj j} {e' : obj k ⟶ obj l}
    {f : (Z i).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z k).carrier}
    {hf : (Z i).orientation.Preserves (Z k).orientation f}
    {g : (Z j).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z l).carrier}
    {hg : (Z j).orientation.Preserves (Z l).orientation g}
    (h : (Piece.one γ hp).IsTranslate f hf g hg q)
    (hexists : ∃ f' hf', (Piece.one γ hp).IsTranslate f' hf' g hg q ∧
      e ≫ diffeoValue map g hg = diffeoValue map f' hf' ≫ e')
    (hexchange : (∀ b, d (!b) 0 ∉ connectedComponent (d b 0) ∧
        Surface.IsOfType (connectedComponent (d b 0)) 0 0 0) →
      ∃ s hs t ht, (Piece.one γ hp).IsTranslate s hs t ht (Piece.one γ hp) ∧
        (t.toHomeomorph : C((Z j).carrier, (Z j).carrier)).Homotopic (ContinuousMap.id _) ∧
        (∃ b, s (d b 0) ∉ connectedComponent (d b 0)) ∧ diffeoValue map s hs ≫ e = e) :
    e ≫ diffeoValue map g hg = diffeoValue map f hf ≫ e' := by
  obtain ⟨f', hf', h', he⟩ := hexists
  let P : (obj i ⟶ obj i) → Prop := fun u =>
    u ≫ e = e ∧ ∀ {X : D} {a b : obj i ⟶ X}, u ≫ a = u ≫ b → a = b
  rcases value_eq_or_exchange map map_comp hhom hxW hW h h' (.refl _) P (fun hfeet => by
      obtain ⟨s, hs, t, ht, h1, h2, h3, h4⟩ := hexchange hfeet
      exact ⟨s, hs, t, ht, h1, h2, h3, h4,
        fun e => diffeoValue_cancel map map_id map_comp hhom s hs e⟩) with
    hv | ⟨u, ⟨hu, hcancel⟩, hv⟩
  · rw [he, hv]
  · refine hcancel ?_
    rw [← Category.assoc, hu, he, hv, Category.assoc]

include map_comp hhom in
/-- **Naturality of a handle of index two**, from some translation with each incoming map and an
exchange of the spheres into which the handle splits. -/
theorem natural_two_of_exists {i j k l : ι} {x : Z i ⟶ Z j} {x' : Z k ⟶ Z l}
    {γ : C(Circle, (Z i).carrier)} {hp : IsBelt (Hom.reverse x : Z j ⟶ Z i) γ}
    {γ' : C(Circle, (Z k).carrier)} {hq : IsBelt (Hom.reverse x' : Z l ⟶ Z k) γ'}
    {W : BordismB (Z j) (Z i)} {d : Bool → EuclideanSpace ℝ (Fin 2) → (Z j).carrier}
    (hxW : (Hom.reverse x : Z j ⟶ Z i) = Hom.mk W) (hW : Handle.IsBeltAt W d γ)
    {e : obj i ⟶ obj j} {e' : obj k ⟶ obj l}
    {f : (Z i).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z k).carrier}
    {hf : (Z i).orientation.Preserves (Z k).orientation f}
    {g : (Z j).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Z l).carrier}
    {hg : (Z j).orientation.Preserves (Z l).orientation g}
    (h : (Piece.two γ hp).IsTranslate f hf g hg (Piece.two γ' hq))
    (hexists : ∃ g' hg', (Piece.two γ hp).IsTranslate f hf g' hg' (Piece.two γ' hq) ∧
      e ≫ diffeoValue map g' hg' = diffeoValue map f hf ≫ e')
    (hexchange : (∀ b, d (!b) 0 ∉ connectedComponent (d b 0) ∧
        Surface.IsOfType (connectedComponent (d b 0)) 0 0 0) →
      ∃ s hs t ht, (Piece.one γ hp).IsTranslate s hs t ht (Piece.one γ hp) ∧
        (t.toHomeomorph : C((Z i).carrier, (Z i).carrier)).Homotopic (ContinuousMap.id _) ∧
        (∃ b, s (d b 0) ∉ connectedComponent (d b 0)) ∧ e ≫ diffeoValue map s hs = e) :
    e ≫ diffeoValue map g hg = diffeoValue map f hf ≫ e' := by
  obtain ⟨g', hg', h', he⟩ := hexists
  rcases value_eq_or_exchange map map_comp hhom hxW hW (Piece.IsTranslate.isTranslate_reverse.1 h)
      (Piece.IsTranslate.isTranslate_reverse.1 h') (.refl _) (fun u => e ≫ u = e) hexchange with
    hv | ⟨u, hu, hv⟩
  · rwa [hv] at he
  · rwa [hv, ← Category.assoc, hu] at he

end BordismPresentation.Surgery
