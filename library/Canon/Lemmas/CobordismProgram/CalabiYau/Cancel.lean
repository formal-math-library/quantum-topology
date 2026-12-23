import Canon.HigherCat.NFold
import Canon.Lemmas.CobordismProgram.TwoObjectsLevels
import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.SegalSpaceIso

/-!
# Cancelling invertible 2-morphisms in a complete target

The columns of a complete 2-fold Segal space are Segal spaces, so a composable pair of classes of
2-morphisms has one composite and an invertible factor cancels.

## Main results

* `CobordismProgram.isSegalSpace_pairLevels_obj`
* `CobordismProgram.existsUnique_isComposite_left`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace CobordismProgram

/-- The columns of a complete 2-fold Segal space are Segal spaces. -/
theorem isSegalSpace_pairLevels_obj {Y : NUpleSimplicialSpace.{0} 2}
    (hY : IsCompleteNFoldSegal Y) (a : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((pairLevels Y).obj a) := by
  let F := (Functor.pi' fun _ : Fin 1 => 𝟭 SimplexCategory) ⋙
    Functor.prod' ((Functor.const _).obj a.unop) (𝟭 _) ⋙ consFunctor 1
  let S := sliceFunctor (1 : Fin 2) fun _ => a.unop
  let c : ∀ (b : SimplexCategory) (i : Fin 2), F.obj b i ≅ S.obj b i := fun b i => match i with
    | ⟨0, _⟩ => Iso.refl a.unop
    | ⟨1, _⟩ => Iso.refl b
  let κ : F ≅ S := NatIso.ofComponents (fun b => Pi.isoMk (c b)) fun {b b'} f => by
    funext i
    match i with
    | ⟨0, _⟩ => exact (Category.comp_id (𝟙 a.unop)).trans (Category.id_comp _).symm
    | ⟨1, _⟩ => exact (Category.comp_id f).trans (Category.id_comp f).symm
  refine (hY.1.1 (1 : Fin 2) fun _ => a.unop).of_iso ?_
  exact NatIso.ofComponents (fun b => Y.mapIso (κ.app b.unop).op) fun {b b'} g =>
    (Y.map_comp _ _).symm.trans ((congrArg Y.map (Quiver.Hom.unop_inj
      (κ.hom.naturality g.unop).symm)).trans (Y.map_comp _ _))

/-- Composable classes of arrows of a Segal space have a composite. -/
theorem exists_isComposite_of_segal {Z : SimplicialObject SSet.{u}} (hZ : IsSegalSpace Z)
    {u v : HoArrow Z} (h : u.tgt = v.src) : ∃ w, HoArrow.IsComposite u v w := by
  obtain ⟨x, y, c⟩ := u
  obtain ⟨y', z, d⟩ := v
  obtain rfl : y = y' := h
  obtain ⟨w, hw, -⟩ := SegalComposition.existsUnique hZ c d
  exact ⟨⟨x, z, w⟩, x, y, z, c, d, w, hw, rfl, rfl, rfl⟩

/-- In a Segal space two classes of arrows have at most one composite. -/
theorem isComposite_unique_of_segal {Z : SimplicialObject SSet.{u}} (hZ : IsSegalSpace Z)
    {u v w w' : HoArrow Z} (h : HoArrow.IsComposite u v w) (h' : HoArrow.IsComposite u v w') :
    w = w' := by
  obtain ⟨x, y, z, p, q, r, hc, rfl, rfl, rfl⟩ := h
  obtain ⟨x', y', z', p', q', r', hc', e₁, e₂, rfl⟩ := h'
  cases e₁
  cases e₂
  rw [(SegalComposition.existsUnique hZ p q).unique hc hc']

/-- Composites of classes of arrows in a Segal space are associative. -/
theorem isComposite_assoc_of_segal {Z : SimplicialObject SSet.{u}} (hZ : IsSegalSpace Z)
    {u v w uv vw x : HoArrow Z} (h₁ : HoArrow.IsComposite u v uv)
    (h₂ : HoArrow.IsComposite v w vw) (h₃ : HoArrow.IsComposite uv w x) :
    HoArrow.IsComposite u vw x := by
  obtain ⟨_, _, _, a, b, ab, hab, rfl, rfl, rfl⟩ := h₁
  obtain ⟨_, _, _, b', c, bc, hbc, eb, rfl, rfl⟩ := h₂
  cases eb
  obtain ⟨_, _, _, ab', c', abc, habc, e₁, e₂, rfl⟩ := h₃
  cases e₁
  cases e₂
  exact ⟨_, _, _, a, bc, abc, SegalComposition.assoc hZ hab habc hbc, rfl, rfl, rfl⟩

/-- In a Segal space an invertible second factor and a composite ending where it does determine
one first factor. -/
theorem existsUnique_isComposite_left {Z : SimplicialObject SSet.{u}} (hZ : IsSegalSpace Z)
    {f w : HoArrow Z} (hf : f.IsIso) (h : f.tgt = w.tgt) :
    ∃! u : HoArrow Z, HoArrow.IsComposite u f w := by
  obtain ⟨⟨g, hg⟩, g', hg'⟩ := hf
  have hid : ∀ u : HoArrow Z, HoArrow.IsComposite u (HoArrow.id u.tgt) u := by
    rintro ⟨x, y, c⟩
    exact ⟨x, y, y, c, _, c, SegalComposition.id_right hZ c, rfl, rfl, rfl⟩
  have hid' : ∀ u : HoArrow Z, HoArrow.IsComposite (HoArrow.id u.src) u u := by
    rintro ⟨x, y, c⟩
    exact ⟨x, x, y, _, c, c, SegalComposition.id_left hZ c, rfl, rfl, rfl⟩
  have ht : g'.tgt = f.src := hg'.endpoints.1
  have hs : g'.src = f.tgt := hg'.endpoints.2.1.symm.trans (HoArrow.src_id _)
  obtain ⟨u, hu⟩ := exists_isComposite_of_segal hZ (u := w) (v := g') (h.symm.trans hs.symm)
  have hgg : g = g' := by
    obtain ⟨y, hy⟩ := exists_isComposite_of_segal hZ (u := HoArrow.id f.tgt) (v := g)
      ((HoArrow.tgt_id _).trans hg.endpoints.1)
    have h₁ := isComposite_assoc_of_segal hZ hg' hg hy
    have h₂ := hid g'
    rw [ht] at h₂
    have e₁ := isComposite_unique_of_segal hZ h₁ h₂
    have h₃ := hid' g
    rw [← hg.endpoints.1] at h₃
    exact (isComposite_unique_of_segal hZ hy h₃).symm.trans e₁
  subst hgg
  obtain ⟨y, hy⟩ := exists_isComposite_of_segal hZ (u := u) (v := f)
    (hu.endpoints.2.2.trans ht)
  have key : HoArrow.IsComposite u f w := by
    have h₁ := isComposite_assoc_of_segal hZ hu hg' hy
    have h₂ := hid w
    rw [← h] at h₂
    exact (isComposite_unique_of_segal hZ h₁ h₂) ▸ hy
  refine ⟨u, key, fun u' hu' => ?_⟩
  have h₁ := isComposite_assoc_of_segal hZ hu' hg hu
  have h₂ := hid u'
  rw [hu'.endpoints.1] at h₂
  exact isComposite_unique_of_segal hZ h₂ h₁

/-- An invertible second factor cancels: it determines the first factor of a composite. -/
theorem isComposite_left_unique {Z : SimplicialObject SSet.{u}} (hZ : IsSegalSpace Z)
    {u u' f w : HoArrow Z} (hf : f.IsIso) (h : HoArrow.IsComposite u f w)
    (h' : HoArrow.IsComposite u' f w) : u = u' :=
  (existsUnique_isComposite_left hZ hf h.endpoints.2.2.symm).unique h h'

end CobordismProgram
