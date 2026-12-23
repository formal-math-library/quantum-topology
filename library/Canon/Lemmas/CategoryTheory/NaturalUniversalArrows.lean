import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# Natural universal arrows

Universal arrows from the values of a functor, natural in its argument, form a universal arrow of
functors.  So functors given by natural universal arrows are determined up to isomorphism, and two of
them commute if the functors that the arrows start from do.

## Main results

* `CategoryTheory.Functor.IsUniversalArrowTo.exists_natIso`: functors given by natural universal
  arrows from isomorphic functors are isomorphic.
* `CategoryTheory.Functor.IsUniversalArrowTo.nonempty_iso_comp`: functors given by universal arrows
  commute.
-/

namespace CategoryTheory.Functor.IsUniversalArrowTo

section

variable {X D E : Type*} [Category* X] [Category* D] [Category* E] {G : D ⥤ E}

/-- A transformation with universal components is a universal arrow of functors. -/
theorem whiskeringRight {P : X ⥤ E} {J : X ⥤ D} {η : P ⟶ J ⋙ G}
    (h : ∀ x, G.IsUniversalArrowTo (η.app x)) :
    ((Functor.whiskeringRight X D E).obj G).IsUniversalArrowTo η := by
  refine fun W => ⟨fun f g e => NatTrans.ext (funext fun x => (h x _).1 (congr_app e x)),
    fun φ => ?_⟩
  choose f hf using fun x => (h x _).2 (φ.app x)
  refine ⟨⟨f, fun x y a => (h x _).1 ?_⟩, NatTrans.ext (funext hf)⟩
  have e₁ := η.naturality a
  have e₂ := φ.naturality a
  dsimp at hf e₁ e₂ ⊢
  rw [G.map_comp, G.map_comp, ← reassoc_of% e₁, hf, reassoc_of% hf, e₂]

/-- **Natural universal arrows** determine the functor of their targets. -/
theorem exists_natIso {P P' : X ⥤ E} (w : P ≅ P') {J J' : X ⥤ D} {η : P ⟶ J ⋙ G}
    (h : ∀ x, G.IsUniversalArrowTo (η.app x)) {η' : P' ⟶ J' ⋙ G}
    (h' : ∀ x, G.IsUniversalArrowTo (η'.app x)) :
    ∃ i : J ≅ J', η ≫ Functor.whiskerRight i.hom G = w.hom ≫ η' := by
  obtain ⟨f, hf⟩ := (whiskeringRight h J').2 (w.hom ≫ η')
  obtain ⟨g, hg⟩ := (whiskeringRight h' J).2 (w.inv ≫ η)
  dsimp only [whiskeringRight_obj_map] at hf hg
  refine ⟨⟨f, g, (whiskeringRight h J).1 ?_, (whiskeringRight h' J').1 ?_⟩, hf⟩
  · dsimp only [whiskeringRight_obj_map]
    rw [whiskerRight_comp, reassoc_of% hf, hg, w.hom_inv_id_assoc, whiskerRight_id']
    exact (Category.comp_id _).symm
  · dsimp only [whiskeringRight_obj_map]
    rw [whiskerRight_comp, reassoc_of% hg, hf, w.inv_hom_id_assoc, whiskerRight_id']
    exact (Category.comp_id _).symm

end

variable {C H H₁ H₂ H₃ : Type*} [Category* C] [Category* H] [Category* H₁] [Category* H₂]
  [Category* H₃] {B : C ⥤ H ⥤ H₁} {T : C ⥤ H ⥤ H} {p : H ⥤ H₁}
  {η : B ⟶ T ⋙ (Functor.whiskeringRight _ _ _).obj p}
  (hη : ∀ c M, p.IsUniversalArrowTo ((η.app c).app M)) {b : H ⥤ H₂} {S : H ⥤ H} {q : H ⥤ H₂}
  {ζ : b ⟶ S ⋙ q} (hζ : ∀ M, q.IsUniversalArrowTo (ζ.app M)) {p' : H₂ ⥤ H₃} {q' : H₁ ⥤ H₃}
  (i : p ⋙ q' ≅ q ⋙ p') {A : H₁ ⥤ H₃} (α : p ⋙ A ≅ b ⋙ p') {A' : C ⥤ H₂ ⥤ H₃}
  (α' : A' ⋙ (whiskeringLeft _ _ _).obj q ≅ B ⋙ (Functor.whiskeringRight _ _ _).obj q')
  (w : B ⋙ (Functor.whiskeringRight _ _ _).obj A ≅ A' ⋙ (whiskeringLeft _ _ _).obj b)
  (hA : ∀ {N M} {ξ : N ⟶ p.obj M}, p.IsUniversalArrowTo ξ →
    p'.IsUniversalArrowTo (A.map ξ ≫ α.hom.app M))
  (hA' : ∀ c {N M} {ξ : N ⟶ q.obj M}, q.IsUniversalArrowTo ξ →
    q'.IsUniversalArrowTo ((A'.obj c).map ξ ≫ (α'.hom.app c).app M))

include hη hζ i w hA hA'

/-- **Functors given by universal arrows commute** if their sources do and keep universal arrows. -/
theorem nonempty_iso_comp : Nonempty (T ⋙ (Functor.whiskeringRight _ _ _).obj S ≅
    T ⋙ (whiskeringLeft _ _ _).obj S) := by
  let δ : p ⋙ A ⟶ S ⋙ q ⋙ p' := α.hom ≫ Functor.whiskerRight ζ p'
  let u : B ⋙ (Functor.whiskeringRight _ _ _).obj A ⟶
      (T ⋙ (Functor.whiskeringRight _ _ _).obj S) ⋙
        (Functor.whiskeringRight _ _ _).obj (q ⋙ p') :=
    Functor.whiskerRight η ((Functor.whiskeringRight _ _ _).obj A) ≫
      Functor.whiskerLeft T ((Functor.whiskeringRight _ _ _).map δ)
  let ε : B ⋙ (Functor.whiskeringRight _ _ _).obj q' ⟶
      T ⋙ (Functor.whiskeringRight _ _ _).obj (q ⋙ p') :=
    Functor.whiskerRight η ((Functor.whiskeringRight _ _ _).obj q') ≫
      Functor.whiskerLeft T ((Functor.whiskeringRight _ _ _).map i.hom)
  let u' : A' ⋙ (whiskeringLeft _ _ _).obj b ⟶ (T ⋙ (whiskeringLeft _ _ _).obj S) ⋙
      (Functor.whiskeringRight _ _ _).obj (q ⋙ p') :=
    Functor.whiskerLeft A' ((whiskeringLeft _ _ _).map ζ) ≫
      Functor.whiskerRight (α'.hom ≫ ε) ((whiskeringLeft _ _ _).obj S)
  have hu (c M) : (q ⋙ p').IsUniversalArrowTo ((u.app c).app M) := by
    have h := (comp_iff (G := q) (hA (hη c M)) (ζ.app ((T.obj c).obj M))).2 (hζ _)
    simpa [u, δ] using h
  have hu' (c M) : (q ⋙ p').IsUniversalArrowTo ((u'.app c).app M) := by
    have h := (comp_iso_iff i _).2
      ((comp_iff (G := p) (hA' c (hζ M)) ((η.app c).app (S.obj M))).2 (hη c _))
    simpa [u', ε] using h
  obtain ⟨j, -⟩ := exists_natIso w (fun c => whiskeringRight (hu c)) fun c => whiskeringRight (hu' c)
  exact ⟨j⟩

end CategoryTheory.Functor.IsUniversalArrowTo
