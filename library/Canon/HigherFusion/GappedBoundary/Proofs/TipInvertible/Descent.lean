/-
A summand of an identity which commutes with whiskered 2-morphisms descends.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.CellFunctors
import Canon.Lemmas.HigherFusion.GappedBoundary.RetractDescent

/-!
# Descent of summands along an arrow with a section

Let `f : u ⟶ x` have a section and `K : x ⟶ z`. An idempotent class on `f ≫ K` that comes from a
retract of the identity and commutes with the 2-morphisms whiskered by `K` is `f` followed by the
class of a retract of the identity of `K`, when idempotent 3-morphisms on `K` split and
endomorphisms of 3-morphisms on `f ≫ K` with one-sided inverses are invertible.

* `HigherFusion.HasSection.exists_retract_whiskerLeft_eq`: descent.
-/

universe v

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 3)} {hX : IsCompleteNFoldSegal X}
  {u x z : X.Obj} {f : (X.homSpace u x).Obj} {g : (X.homSpace x u).Obj}

/-- **An idempotent summand which commutes with whiskered 2-morphisms descends.** -/
theorem HasSection.exists_retract_whiskerLeft_eq (hf : HasSection hX f g)
    (K : (X.homSpace x z).Obj) {d : (X.homSpace u z).Obj}
    (j : (arrowHom hX u x).obj (hoCat.mk f) ≫ (arrowHom hX x z).obj (hoCat.mk K) ≅
      (arrowHom hX u z).obj (hoCat.mk d))
    [IsIdempotentComplete (hoCat ((X.homSpace x z).homSpace K K))]
    (hfin : ∀ (w : hoCat ((X.homSpace u z).homSpace d d)) (s t : w ⟶ w),
      s ≫ t = 𝟙 w → t ≫ s = 𝟙 w)
    {q : ((X.homSpace u z).homSpace d d).Obj}
    (R : Retract (hoCat.mk q) (hoCat.mk ((X.homSpace u z).idHom d)))
    {P : (arrowHom hX u x).obj (hoCat.mk f) ≫ (arrowHom hX x z).obj (hoCat.mk K) ⟶
      (arrowHom hX u x).obj (hoCat.mk f) ≫ (arrowHom hX x z).obj (hoCat.mk K)}
    (hq : P = j.hom ≫ (arrowHom hX u z).map (hoCat.homMk q) ≫ j.inv) (hP : P ≫ P = P)
    (hψ : ∀ (A : markedObj (n := n + 1) hX u ⟶ markedObj (n := n + 1) hX u)
      (ψ : A ≫ (arrowHom hX u x).obj (hoCat.mk f) ⟶ (arrowHom hX u x).obj (hoCat.mk f)),
      A ◁ P ≫ (α_ _ _ _).inv ≫ ψ ▷ _ = (α_ _ _ _).inv ≫ ψ ▷ _ ≫ P) :
    ∃ e : ((X.homSpace x z).homSpace K K).Obj,
      Nonempty (Retract (hoCat.mk e) (hoCat.mk ((X.homSpace x z).idHom K))) ∧
        (arrowHom hX u x).obj (hoCat.mk f) ◁ (arrowHom hX x z).map (hoCat.homMk e) = P := by
  obtain ⟨g₀, f₀, c, τ, a, b, ⟨ig⟩, ⟨if₀⟩, ⟨r⟩⟩ := id hf
  obtain ⟨a, rfl⟩ := hoCat.mk_bijective.2 a
  obtain ⟨b, rfl⟩ := hoCat.mk_bijective.2 b
  obtain ⟨jx⟩ := (nonempty_iso_id_markedHom_idHom (n := n + 1) hX x).map Iso.symm
  have hB := isCompleteNFoldSegal_homSpace hX x z
  have hD := isCompleteNFoldSegal_homSpace hX u z
  have hU := isCompleteNFoldSegal_homSpace hX x x
  let F := (arrowHom hX u x).obj (hoCat.mk f)
  let G := (arrowHom hX x u).obj (hoCat.mk g)
  let H := (arrowHom hX x z).obj (hoCat.mk K)
  let E : (arrowHom hX x x).obj (hoCat.mk c) ≅ G ≫ F :=
    (arrowFrame hX x u x).iso τ ≪≫ Bicategory.whiskerRightIso ((arrowHom hX x u).mapIso ig) _ ≪≫
      Bicategory.whiskerLeftIso _ ((arrowHom hX u x).mapIso if₀)
  let am := (arrowHom hX x x).map (hoCat.homMk a)
  let bm := (arrowHom hX x x).map (hoCat.homMk b)
  let a' : 𝟙 _ ⟶ G ≫ F := jx.hom ≫ am ≫ E.hom
  let b' : G ≫ F ⟶ 𝟙 _ := E.inv ≫ bm ≫ jx.inv
  obtain ⟨W, hW, hW'⟩ := exists_whiskerLeftFunctor hX f j.inv j.hom
  have := hW g hf inferInstance inferInstance
  obtain ⟨V, -, hV⟩ := exists_whiskerLeftFunctor hX g (b := d) (b' := d) (d := K) (d' := K)
    ((λ_ H).inv ≫ a' ▷ H ≫ (α_ G F H).hom ≫ G ◁ j.hom)
    (G ◁ j.inv ≫ (α_ G F H).inv ≫ b' ▷ H ≫ (λ_ H).hom)
  obtain ⟨Φ, hΦ⟩ := exists_whiskerRightFunctor hX K (a := X.idHom x) (a' := X.idHom x) (d := K)
    (d' := K) ((λ_ H).inv ≫ jx.hom ▷ H) (jx.inv ▷ H ≫ (λ_ H).hom)
  -- the identity of `K` is a retract of its image under the composite
  obtain ⟨i₁⟩ := nonempty_iso_of_homMk_eq hB (a := (X.homSpace x z).idHom K)
    (a' := (Φ.obj (hoCat.mk ((X.homSpace x x).idHom (X.idHom x)))).as)
    ((arrowHom hX x z).map_injective (by
      rw [hΦ]
      change _ = _ ≫ (arrowHom hX x x).map
        (hoCat.homMk ((X.homSpace x x).idHom (X.idHom x))) ▷ _ ≫ _
      simp [hoCat.homMk_idHom, H]))
  have hVW : ∀ y : hoCat ((X.homSpace u z).homSpace d d),
      (arrowHom hX x z).map (hoCat.homMk (V.obj y).as) = (λ_ H).inv ≫ a' ▷ H ≫ (α_ G F H).hom ≫
        G ◁ (j.hom ≫ (arrowHom hX u z).map (hoCat.homMk y.as) ≫ j.inv) ≫ (α_ G F H).inv ≫
          b' ▷ H ≫ (λ_ H).hom := fun y => by
    rw [hV]
    simp [G]
  obtain ⟨i₂⟩ := nonempty_iso_of_homMk_eq hB
    (a := (Φ.obj ((compFunctor hU (X.idHom x) c (X.idHom x)).obj (hoCat.mk a, hoCat.mk b))).as)
    (a' := (V.obj (W.obj (hoCat.mk ((X.homSpace x z).idHom K)))).as)
    ((arrowHom hX x z).map_injective (by
      rw [hΦ, hVW, hW', homMk_compFunctor_obj, Functor.map_comp]
      change _ = _ ≫ _ ≫ _ ≫ G ◁ (j.hom ≫ (j.inv ≫ F ◁ (arrowHom hX x z).map
        (hoCat.homMk ((X.homSpace x z).idHom K)) ≫ j.hom) ≫ j.inv) ≫ _
      simp [a', b', am, bm, F, G, H, hoCat.homMk_idHom]
      rfl))
  let rK : Retract (hoCat.mk ((X.homSpace x z).idHom K))
      (V.obj (W.obj (hoCat.mk ((X.homSpace x z).idHom K)))) :=
    (Retract.ofIso i₁).trans ((r.map Φ).trans (Retract.ofIso i₂))
  -- composing with the summand after
  obtain ⟨ρ⟩ := nonempty_compFunctor_rightUnit hD (a := d) (b := d)
  let C := Functor.curry.obj (CategoryTheory.Prod.swap _ _ ⋙ compFunctor hD d d d)
  let eC : ∀ k, C.obj k ≅ compRight hD d k := fun k =>
    NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm
  let R₀ : Retract (compRight hD d (hoCat.mk q)) (𝟭 _) :=
    (Retract.ofIso (eC _).symm).trans ((R.map C).trans (Retract.ofIso (eC _ ≪≫ ρ)))
  have hcl : ∀ y, (arrowHom hX u z).map (hoCat.homMk ((compRight hD d (hoCat.mk q)).obj y).as) =
      (arrowHom hX u z).map (hoCat.homMk y.as) ≫ (arrowHom hX u z).map (hoCat.homMk q) :=
    fun y => by
    rw [← Functor.map_comp]
    exact congrArg _ (homMk_compFunctor_obj hD y (hoCat.mk q))
  have hPj : (arrowHom hX u z).map (hoCat.homMk q) = j.inv ≫ P ≫ j.hom := by simp [hq]
  have h1 : (arrowHom hX u z).map (hoCat.homMk (W.obj (hoCat.mk ((X.homSpace x z).idHom K))).as) =
      𝟙 _ := by
    rw [hW']
    change j.inv ≫ _ ◁ (arrowHom hX x z).map (hoCat.homMk ((X.homSpace x z).idHom K)) ≫ j.hom = _
    simp [hoCat.homMk_idHom]
  -- the composite commutes with the summand
  let ψ : (F ≫ G) ≫ F ⟶ F := (α_ F G F).hom ≫ F ◁ b' ≫ (ρ_ F).hom
  have hS : ∀ y, (arrowHom hX u z).map (hoCat.homMk (W.obj (V.obj y)).as) = j.inv ≫
      F ◁ ((λ_ H).inv ≫ a' ▷ H ≫ (α_ G F H).hom) ≫ (α_ F G _).inv ≫
        (F ≫ G) ◁ (j.hom ≫ (arrowHom hX u z).map (hoCat.homMk y.as) ≫ j.inv) ≫
          (α_ _ F H).inv ≫ ψ ▷ H ≫ j.hom := fun y => by
    rw [hW', hVW]
    simp [F, H, ψ]
  have e₁ : ∀ y, (arrowHom hX u z).map (hoCat.homMk y.as) = j.inv ≫ P ≫ j.hom →
      (arrowHom hX u z).map (hoCat.homMk (W.obj (V.obj y)).as) =
        (arrowHom hX u z).map (hoCat.homMk
          (W.obj (V.obj (W.obj (hoCat.mk ((X.homSpace x z).idHom K))))).as) ≫
            j.inv ≫ P ≫ j.hom := fun y hy => by
    rw [hS, hS, hy, h1]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
    rw [Category.id_comp, Iso.hom_inv_id, Bicategory.whiskerLeft_id, Category.id_comp,
      reassoc_of% (hψ (F ≫ G) ψ)]
  have hPd : (arrowHom hX u z).map (hoCat.homMk ((compRight hD d (hoCat.mk q)).obj
      (W.obj (hoCat.mk ((X.homSpace x z).idHom K)))).as) = j.inv ≫ P ≫ j.hom := by
    rw [hcl, h1, hPj]
    exact Category.id_comp _
  let w := W.obj (hoCat.mk ((X.homSpace x z).idHom K))
  let Q := compRight hD d (hoCat.mk q)
  obtain ⟨e, rE, ⟨ie⟩⟩ := exists_retract_map_iso W V rK R₀
    (nonempty_iso_of_homMk_eq hD (a := (W.obj (V.obj (Q.obj w))).as)
      (a' := (Q.obj (W.obj (V.obj w))).as) ((arrowHom hX u z).map_injective (by
      rw [hcl, e₁ _ hPd, hPj])))
    (nonempty_iso_of_homMk_eq hD (a := (Q.obj (W.obj (V.obj (Q.obj w)))).as)
      (a' := (W.obj (V.obj (Q.obj w))).as) ((arrowHom hX u z).map_injective (by
      rw [hcl, e₁ _ hPd, hPj, Category.assoc, Category.assoc, Category.assoc]
      simp [reassoc_of% hP])))
    hfin
  refine ⟨e.as, ⟨rE⟩, ?_⟩
  have he := congrArg (arrowHom hX u z).map (homMk_eq_of_iso hD
    (p := (W.obj e).as) (q := (Q.obj w).as) ie)
  rw [hW', hPd, cancel_epi, cancel_mono] at he
  exact he

end HigherFusion

end
