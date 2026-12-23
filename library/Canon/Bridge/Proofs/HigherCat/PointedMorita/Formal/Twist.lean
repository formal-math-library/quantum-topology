import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.StrictGluing

/-!
# Triangles with the same edges differ by an isomorphism

In the vertical homotopy categories an arrow between triangles is not determined by its two
edges: two such arrows differ by a loop of the arrows at the middle vertex.  When the middle
arrow is an identity this loop is realised by an automorphism of the target.  The property
passes from a weak calculus, where the middle arrow is a path, to its families.

## Main definitions and results

* `HigherCat.PointedMorita.SquareData.HasTwists`, `HigherCat.PointedMorita.WeakCalculus.HasTwists`
* `HigherCat.PointedMorita.WeakCalculus.HasTwists.squareCalculus`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

/-- Arrows between the same triangles with the same edges and an identity at the middle vertex
differ by an invertible endomorphism of the target. -/
def SquareData.HasTwists (C : SquareData.{u}) : Prop :=
  ∀ (w w' : C.Mor 2) (x : C.Ob 0), C.src w = C.src w' → C.tgt w = C.tgt w' →
    C.resM (vtx ![0, 1]) w = C.resM (vtx ![0, 1]) w' →
    C.resM (vtx ![1, 2]) w = C.resM (vtx ![1, 2]) w' → C.resM (vtx ![1]) w = C.one x →
    ∃ (u : C.Mor 2) (h : C.tgt w = C.src u), C.IsIso u ∧ C.comp w u h = w'

namespace WeakCalculus

/-- Arrows between the same triangles with the same edges and a path at the middle vertex
differ by an invertible endomorphism of the target. -/
def HasTwists (E : WeakCalculus.{u}) : Prop :=
  ∀ w w' : E.Mor 2, E.src w = E.src w' → E.tgt w = E.tgt w' →
    E.resM (vtx ![0, 1]) w = E.resM (vtx ![0, 1]) w' →
    E.resM (vtx ![1, 2]) w = E.resM (vtx ![1, 2]) w' → E.IsPath (E.resM (vtx ![1]) w) →
    ∃ (u : E.Mor 2) (h : E.tgt w = E.src u), E.IsIso u ∧ E.comp w u h = w'

variable {E : WeakCalculus.{u}}

/-- The families of a weak calculus with twists have twists. -/
theorem HasTwists.squareCalculus (hE : E.HasTwists) : E.squareCalculus.HasTwists := by
  intro (w : FamilyHom E 2) (w' : FamilyHom E 2) (x : Family E 0) (hs : w.dom = w'.dom)
    (ht : w.cod = w'.cod) (h₀ : w.restrict (vtx ![0, 1]) = w'.restrict (vtx ![0, 1]))
    (h₁ : w.restrict (vtx ![1, 2]) = w'.restrict (vtx ![1, 2]))
    (hm : w.restrict (vtx ![1]) = FamilyHom.id x)
  have side : ∀ {a : ℕ} (ρ : ⦋a⦌ ⟶ ⦋2⦌), w.restrict ρ = w'.restrict ρ →
      E.resM ρ (w.app (𝟙 _)) = E.resM ρ (w'.app (𝟙 _)) := fun {a} ρ e => by
    have e' : w.app ρ = w'.app ρ := by
      simpa [FamilyHom.restrict] using congrArg (fun k : FamilyHom E a => k.app (𝟙 ⦋a⦌)) e
    have c := w.commutes_app ρ
    rw [e', hs, ht] at c
    exact commutes_unique_left (w'.cod.isPath_cmp _ _) c (w'.commutes_app ρ)
  have hp : E.IsPath (E.resM (vtx ![1]) (w.app (𝟙 _))) := by
    have e : w.app (vtx ![1]) = E.one (x.pt (𝟙 _)) := by
      simpa [FamilyHom.restrict, FamilyHom.id] using
        congrArg (fun k : FamilyHom E 0 => k.app (𝟙 ⦋0⦌)) hm
    obtain ⟨h, h', c⟩ := w.commutes_app (vtx (m := 0) ![1])
    have hl : E.tgt (E.resM (vtx ![1]) (w.app (𝟙 _))) =
      E.src (w.cod.cmp (vtx ![1]) (𝟙 _)) := h'
    have hr : E.tgt (E.comp (w.dom.cmp (vtx ![1]) (𝟙 _)) (w.app (vtx ![1])) h) =
        E.src (E.symmPath (w.cod.isPath_cmp (vtx ![1]) (𝟙 _))) := by
      rw [c, E.tgt_comp, src_symmPath]
    have key : E.resM (vtx ![1]) (w.app (𝟙 _)) = E.comp _ _ hr := by
      rw [E.comp_congr c rfl, E.assoc _ _ _ hl (src_symmPath _).symm,
        E.comp_congr rfl (comp_symmPath _ _)]
      exact (E.comp_one' _).symm
    rw [key]
    refine E.isPath_comp _ (E.isPath_comp _ (w.dom.isPath_cmp _ _) ?_) (isPath_symmPath _)
    exact e ▸ E.isPath_one _
  obtain ⟨u₀, hu, hu', e⟩ := hE (w.app (𝟙 _)) (w'.app (𝟙 _))
    (by rw [w.src_app, w'.src_app, hs]) (by rw [w.tgt_app, w'.tgt_app, ht]) (side _ h₀)
    (side _ h₁) hp
  have u₀s : E.src u₀ = w.cod.pt (𝟙 _) := hu.symm.trans (w.tgt_app _)
  have u₀t : E.tgt u₀ = w.cod.pt (𝟙 _) := by
    have e' := congrArg E.tgt e
    rwa [E.tgt_comp, w'.tgt_app, ← ht] at e'
  obtain ⟨u, us, ut, hua⟩ := FamilyHom.exists_of_app_id w.cod w.cod u₀ u₀s u₀t
  refine ⟨u, us.symm, (E.families_isIso_iff u).2 (hua ▸ hu'), FamilyHom.ext_id hs
    (ut.trans ht) ?_⟩
  exact (E.comp_congr rfl hua _).trans e

end WeakCalculus

end HigherCat.PointedMorita
