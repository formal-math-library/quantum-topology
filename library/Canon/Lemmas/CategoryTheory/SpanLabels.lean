/-
Functors between categories whose objects and morphisms carry labels.
-/
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Whiskering

/-!
# Functors out of categories with labelled objects and morphisms

When labels exhaust the objects of a category up to isomorphism and the morphisms between labelled
objects, a natural isomorphism of functors out of it is the same as one on labels. So functors that
carry labels to labels commute with every operation that is described on labels, such as composition
of arrows; the operation is given here as a span of functors `V ⟵ W ⟶ V₃` whose first leg is fully
faithful.

## Main definitions and results

* `CategoryTheory.exists_natIso_of_labels`: natural isomorphisms from labels.
* `CategoryTheory.SpanLabels`: an operation given on labels.
* `CategoryTheory.SpanLabels.exists_natIso`: functors that carry labels to labels commute with
  operations given on labels.
-/

namespace CategoryTheory

section

variable {ι V W : Type*} [Category V] [Category W] {S : ι → ι → Type*} {F : ι → V}
  {m : ∀ {i j : ι}, S i j → (F i ⟶ F j)}

/-- Two functors are isomorphic as soon as they are so on labelled objects, naturally for labelled
morphisms, when the labels exhaust the objects up to isomorphism and the morphisms between labelled
objects. -/
theorem exists_natIso_of_labels (hF : ∀ x : V, ∃ i, Nonempty (F i ≅ x))
    (hm : ∀ {i j : ι} (φ : F i ⟶ F j), ∃ s : S i j, m s = φ) (G G' : V ⥤ W)
    (g : ∀ i, G.obj (F i) ≅ G'.obj (F i))
    (hg : ∀ {i j : ι} (s : S i j),
      G.map (m s) ≫ (g j).hom = (g i).hom ≫ G'.map (m s)) :
    ∃ θ : G ≅ G', ∀ i, θ.app (F i) = g i := by
  choose j hj using hF
  let e : ∀ x, F (j x) ≅ x := fun x => (hj x).some
  have nat : ∀ {i i' : ι} (φ : F i ⟶ F i'), G.map φ ≫ (g i').hom = (g i).hom ≫ G'.map φ := by
    intro i i' φ
    obtain ⟨s, rfl⟩ := hm φ
    exact hg s
  refine ⟨NatIso.ofComponents (fun x => G.mapIso (e x).symm ≪≫ g (j x) ≪≫ G'.mapIso (e x))
    fun {x y} φ => ?_, fun i => ?_⟩
  · have h := nat ((e x).hom ≫ φ ≫ (e y).inv)
    simp only [Functor.map_comp, Category.assoc] at h
    have h' := (G.mapIso (e x)).inv ≫= (h =≫ G'.map (e y).hom)
    simpa [← Functor.map_comp] using h'
  · ext
    have h := nat (e (F i)).hom
    simp [← h]

end

section

variable {T : Type*} {S : T → T → Type*} {W V V₃ W' V' V₃' : Type*} [Category W] [Category V]
  [Category V₃] [Category W'] [Category V'] [Category V₃']

/-- An operation given on labels. The functors `P` and `Φ` have the same source; in the use made of
them `P` sends a composition witness to its two sides and `Φ` to its composite. The labels are
objects `H τ` and `K τ` of the two targets and morphisms `Hm` and `Km` between them; every `H τ` and
`K τ` are, up to isomorphism, the images of one object of the source, and every `Hm s` and `Km s`
those of one morphism. -/
structure SpanLabels (P : W ⥤ V) (Φ : W ⥤ V₃) {H : T → V} {K : T → V₃}
    (Hm : ∀ τ τ' : T, S τ τ' → (H τ ⟶ H τ'))
    (Km : ∀ τ τ' : T, S τ τ' → (K τ ⟶ K τ')) where
  /-- The objects of the source over the labelled objects. -/
  obj : T → W
  /-- Their images under the first functor. -/
  fst (τ : T) : P.obj (obj τ) ≅ H τ
  /-- Their images under the second functor. -/
  snd (τ : T) : Φ.obj (obj τ) ≅ K τ
  /-- The morphisms of the source over the labelled morphisms. -/
  map {τ τ' : T} : S τ τ' → (obj τ ⟶ obj τ')
  /-- Their images under the first functor. -/
  map_fst {τ τ' : T} (s : S τ τ') : P.map (map s) ≫ (fst τ').hom = (fst τ).hom ≫ Hm τ τ' s
  /-- Their images under the second functor. -/
  map_snd {τ τ' : T} (s : S τ τ') : Φ.map (map s) ≫ (snd τ').hom = (snd τ).hom ≫ Km τ τ' s

variable {P : W ⥤ V} {Φ : W ⥤ V₃} {P' : W' ⥤ V'} {Φ' : W' ⥤ V₃'}
  {H : T → V} {K : T → V₃} {Hm : ∀ τ τ' : T, S τ τ' → (H τ ⟶ H τ')}
  {Km : ∀ τ τ' : T, S τ τ' → (K τ ⟶ K τ')}
  {H' : T → V'} {K' : T → V₃'} {Hm' : ∀ τ τ' : T, S τ τ' → (H' τ ⟶ H' τ')}
  {Km' : ∀ τ τ' : T, S τ τ' → (K' τ ⟶ K' τ')}

/-- Functors that carry the labels of one span to those of another commute with the second legs
as soon as they do so with the first ones, these being equivalences. -/
theorem SpanLabels.exists_natIso [P.Full] [P.Faithful] [P'.Full] [P'.Faithful]
    (L : SpanLabels P Φ Hm Km) (L' : SpanLabels P' Φ' Hm' Km')
    (hH : ∀ x : V, ∃ τ, Nonempty (H τ ≅ x))
    (hHm : ∀ {τ τ' : T} (φ : H τ ⟶ H τ'), ∃ s : S τ τ', Hm _ _ s = φ)
    {E : V ⥤ V'} {E₃ : V₃ ⥤ V₃'} (e : ∀ τ, E.obj (H τ) ≅ H' τ) (e₃ : ∀ τ, E₃.obj (K τ) ≅ K' τ)
    (he : ∀ {τ τ' : T} (s : S τ τ'), E.map (Hm _ _ s) ≫ (e τ').hom = (e τ).hom ≫ Hm' _ _ s)
    (he₃ : ∀ {τ τ' : T} (s : S τ τ'), E₃.map (Km _ _ s) ≫ (e₃ τ').hom = (e₃ τ).hom ≫ Km' _ _ s)
    {Z : W ⥤ W'} (θ : Z ⋙ P' ≅ P ⋙ E) : Nonempty (Z ⋙ Φ' ≅ Φ ⋙ E₃) := by
  let z : ∀ τ, Z.obj (L.obj τ) ≅ L'.obj τ := fun τ => P'.preimageIso
    (θ.app (L.obj τ) ≪≫ E.mapIso (L.fst τ) ≪≫ e τ ≪≫ (L'.fst τ).symm)
  have hz : ∀ {τ τ' : T} (s : S τ τ'), Z.map (L.map s) ≫ (z τ').hom = (z τ).hom ≫ L'.map s := by
    intro τ τ' s
    refine P'.map_injective ?_
    have h₀ : P'.map (Z.map (L.map s)) ≫ θ.hom.app (L.obj τ') =
      θ.hom.app (L.obj τ) ≫ E.map (P.map (L.map s)) := θ.hom.naturality (L.map s)
    have h₁ : E.map (P.map (L.map s)) ≫ E.map (L.fst τ').hom =
        E.map (L.fst τ).hom ≫ E.map (Hm _ _ s) := by
      rw [← Functor.map_comp, L.map_fst, Functor.map_comp]
    have h₂ : Hm' _ _ s ≫ (L'.fst τ').inv = (L'.fst τ).inv ≫ P'.map (L'.map s) := by
      rw [Iso.comp_inv_eq, Category.assoc, L'.map_fst, Iso.inv_hom_id_assoc]
    simp only [z, Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
      Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
    rw [reassoc_of% h₀, reassoc_of% h₁, reassoc_of% (he s), h₂]
  refine (exists_natIso_of_labels (F := L.obj) (m := fun {_ _} s => L.map s)
    (fun x => ?_) (fun {τ τ'} φ => ?_) (Z ⋙ Φ') (Φ ⋙ E₃)
    (fun τ => Φ'.mapIso (z τ) ≪≫ L'.snd τ ≪≫ (e₃ τ).symm ≪≫ E₃.mapIso (L.snd τ).symm)
    (fun {τ τ'} s => ?_)).elim fun η _ => ⟨η⟩
  · obtain ⟨τ, ⟨i⟩⟩ := hH (P.obj x)
    exact ⟨τ, ⟨P.preimageIso (L.fst τ ≪≫ i)⟩⟩
  · obtain ⟨s, hs⟩ := hHm ((L.fst τ).inv ≫ P.map φ ≫ (L.fst τ').hom)
    refine ⟨s, P.map_injective ?_⟩
    rw [← cancel_mono (L.fst τ').hom, L.map_fst, hs, Iso.hom_inv_id_assoc]
  · have h₁ : Φ'.map (Z.map (L.map s)) ≫ Φ'.map (z τ').hom =
        Φ'.map (z τ).hom ≫ Φ'.map (L'.map s) := by
      rw [← Functor.map_comp, hz, Functor.map_comp]
    have h₂ : Km' _ _ s ≫ (e₃ τ').inv = (e₃ τ).inv ≫ E₃.map (Km _ _ s) := by
      rw [Iso.comp_inv_eq, Category.assoc, he₃, Iso.inv_hom_id_assoc]
    have h₃ : E₃.map (Km _ _ s) ≫ E₃.map (L.snd τ').inv =
        E₃.map (L.snd τ).inv ≫ E₃.map (Φ.map (L.map s)) := by
      refine (E₃.map_comp _ _).symm.trans ((congrArg E₃.map ?_).trans (E₃.map_comp _ _))
      rw [Iso.comp_inv_eq, Category.assoc, L.map_snd, Iso.inv_hom_id_assoc]
    simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
    rw [reassoc_of% h₁, reassoc_of% (L'.map_snd s), reassoc_of% h₂, h₃]

end

end CategoryTheory
