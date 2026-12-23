import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaPoints

/-!
# Restriction of arrows of totals as conjugation

The image of the total of a family under a map of `K` is isomorphic to the total of the restricted
family.  Restriction of arrows of totals is conjugation by these isomorphisms, which compose
along composites of maps of `K`.

## Main definitions and results

* `HigherCat.GammaFibred.Fam.resIso`, `HigherCat.GammaFibred.Fam.resHom_eq`,
  `HigherCat.GammaFibred.Fam.map_resIso`
* `HigherCat.GammaFibred.Fam.map_conj`, `HigherCat.GammaFibred.Fam.resHom_conj`: restriction of
  arrows given by conjugation.
-/

universe u

open CategoryTheory

namespace HigherCat.GammaFibred

variable {K : Type} [Category.{0} K] {P : SegalGamma × K ⥤ Cat.{u, u}}
  (hP : HasSegalEquivalences P)

namespace Fam

variable {n m l : K}

/-- The image of a total maps to the total of the restriction. -/
theorem exists_resIso (θ : n ⟶ m) (X : Fam P n) :
    ∃ h : (P.map (hom₂ (𝟙 _) θ)).toFunctor.obj (X.total hP) ⟶ (X.res θ).total hP,
      push (hom₂ (𝟙 _) θ) (X.total hP) ≫ vert h = onTotal hP (isFull_resArr hP θ X) := by
  obtain ⟨g, hg, e⟩ := exists_factor (isCocart_push (hom₂ (𝟙 _) θ) (X.total hP))
    (onTotal hP (isFull_resArr hP θ X)) (𝟙 _)
    ((onTotal_base hP _).trans (Category.comp_id _).symm)
  obtain ⟨h, rfl⟩ := exists_vert_eq g hg
  exact ⟨h, e⟩

/-- The isomorphism of the image of a total with the total of the restriction. -/
noncomputable def resIso (θ : n ⟶ m) (X : Fam P n) :
    (P.map (hom₂ (𝟙 _) θ)).toFunctor.obj (X.total hP) ⟶ (X.res θ).total hP :=
  (exists_resIso hP θ X).choose

/-- The defining property of this isomorphism. -/
@[reassoc]
theorem push_resIso (θ : n ⟶ m) (X : Fam P n) :
    push (hom₂ (𝟙 _) θ) (X.total hP) ≫ vert (resIso hP θ X) =
      onTotal hP (isFull_resArr hP θ X) :=
  (exists_resIso hP θ X).choose_spec

instance (θ : n ⟶ m) (X : Fam P n) : IsIso (resIso hP θ X) :=
  (isCocart_vert_iff _).1 ((isCocart_push _ (X.total hP)).of_comp (by
    rw [push_resIso]
    exact isCocart_onTotal hP _ (isCocart_resArr hP θ X)))

/-- Restriction is conjugation by these isomorphisms. -/
theorem resIso_resHom (θ : n ⟶ m) {X Y : Fam P n} (f : X.total hP ⟶ Y.total hP) :
    resIso hP θ X ≫ resHom hP θ f =
      (P.map (hom₂ (𝟙 _) θ)).toFunctor.map f ≫ resIso hP θ Y := by
  refine vert_injective (hom_ext_of_isCocart (isCocart_push (hom₂ (𝟙 _) θ) (X.total hP)) ?_ ?_)
  · rw [vert_base, vert_base]
  · rw [vert_comp, vert_comp, push_resIso_assoc, reassoc_of% vert_push (hom₂ (𝟙 _) θ) f,
      push_resIso]
    exact (isSquare_resHom hP θ f).symm

/-- Restriction of an arrow, written out. -/
theorem resHom_eq (θ : n ⟶ m) {X Y : Fam P n} (f : X.total hP ⟶ Y.total hP) :
    resHom hP θ f =
      inv (resIso hP θ X) ≫ (P.map (hom₂ (𝟙 _) θ)).toFunctor.map f ≫ resIso hP θ Y := by
  rw [← resIso_resHom, IsIso.inv_hom_id_assoc]

/-- Images of totals along composites. -/
theorem map_map_total (θ : n ⟶ m) (ψ : m ⟶ l) (z : P.obj (((1 : ℕ) : SegalGamma), n)) :
    (P.map (hom₂ (𝟙 _) ψ)).toFunctor.obj ((P.map (hom₂ (𝟙 _) θ)).toFunctor.obj z) =
      (P.map (hom₂ (𝟙 _) (θ ≫ ψ))).toFunctor.obj z :=
  congrArg (fun F : P.obj (((1 : ℕ) : SegalGamma), n) ⟶ P.obj (((1 : ℕ) : SegalGamma), l) =>
      F.toFunctor.obj z)
    ((P.map_comp _ _).symm.trans (congrArg P.map (Prod.ext (Category.id_comp _) rfl)))

/-- The isomorphisms compose along composites. -/
theorem map_resIso (θ : n ⟶ m) (ψ : m ⟶ l) (X : Fam P n) :
    (P.map (hom₂ (𝟙 _) ψ)).toFunctor.map (resIso hP θ X) ≫ resIso hP ψ (X.res θ) ≫
        eqToHom (congrArg (total hP) (res_res θ ψ X)) =
      eqToHom (map_map_total θ ψ (X.total hP)) ≫ resIso hP (θ ≫ ψ) X := by
  have hv : ∀ {c : SegalGamma × K} {a b : P.obj c} (h : a = b),
      vert (eqToHom h) = eqToHom (congrArg (Grothendieck.mk c) h) := by
    intro c a b h
    subst h
    simp [vert_id]
  have hT : ∀ {A B : Fam P l} (h : A = B),
      vert (eqToHom (congrArg (total hP) h)) = onTotal hP (isFull_eqToHom hP h) := by
    intro A B h
    subst h
    simp only [eqToHom_refl]
    rw [vert_id]
    exact (onTotal_id hP A).symm
  refine vert_injective (hom_ext_of_isCocart
    ((isCocart_push (hom₂ (𝟙 _) θ) (X.total hP)).comp (isCocart_push (hom₂ (𝟙 _) ψ) _)) ?_ ?_)
  · rw [vert_base, vert_base]
  · simp only [vert_comp, Category.assoc]
    rw [reassoc_of% vert_push (hom₂ (𝟙 _) ψ) (resIso hP θ X), push_resIso_assoc,
      push_resIso_assoc, hT (res_res θ ψ X), hv, onTotal_comp, onTotal_comp,
      reassoc_of% push_comp (hom₂ (𝟙 _) θ) (hom₂ (𝟙 _) ψ) (hom₂ (𝟙 _) (θ ≫ ψ))
        (Prod.ext (Category.id_comp _).symm rfl) (X.total hP), push_resIso]
    exact onTotal_congr hP _ _ (resArr_resArr hP θ ψ X)

/-- The image of an arrow given by conjugation is a conjugate of its restriction. -/
theorem map_conj (θ : n ⟶ m) (ψ : m ⟶ l) {X Y : Fam P n}
    (f : (X.res θ).total hP ⟶ (Y.res θ).total hP) :
    (P.map (hom₂ (𝟙 _) ψ)).toFunctor.map (resIso hP θ X ≫ f ≫ inv (resIso hP θ Y)) =
      eqToHom (map_map_total θ ψ (X.total hP)) ≫
        (resIso hP (θ ≫ ψ) X ≫ (eqToHom (congrArg (total hP) (res_res θ ψ X).symm) ≫
          resHom hP ψ f ≫ eqToHom (congrArg (total hP) (res_res θ ψ Y))) ≫
            inv (resIso hP (θ ≫ ψ) Y)) ≫
          eqToHom (map_map_total θ ψ (Y.total hP)).symm := by
  have hX := map_resIso hP θ ψ X
  have hY := map_resIso hP θ ψ Y
  rw [← cancel_mono ((P.map (hom₂ (𝟙 _) ψ)).toFunctor.map (resIso hP θ Y) ≫
    resIso hP ψ (Y.res θ) ≫ eqToHom (congrArg (total hP) (res_res θ ψ Y)))]
  conv_rhs => rw [hY]
  simp only [Category.assoc, Functor.map_comp, Functor.map_inv, IsIso.inv_hom_id_assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, IsIso.inv_hom_id, Category.comp_id]
  rw [← reassoc_of% resIso_resHom hP ψ f, ← reassoc_of% hX]
  simp

/-- The restriction of an arrow given by conjugation is such an arrow along the composite. -/
theorem resHom_conj (θ : n ⟶ m) (ψ : m ⟶ l) {Z : Fam P n}
    {z : P.obj (((1 : ℕ) : SegalGamma), n)} (σ : Z.total hP ⟶ z) {X : Fam P m}
    (i : (P.map (hom₂ (𝟙 _) θ)).toFunctor.obj z ⟶ X.total hP) :
    resHom hP ψ (inv (resIso hP θ Z) ≫ (P.map (hom₂ (𝟙 _) θ)).toFunctor.map σ ≫ i) =
      eqToHom (congrArg (total hP) (res_res θ ψ Z)) ≫ inv (resIso hP (θ ≫ ψ) Z) ≫
        (P.map (hom₂ (𝟙 _) (θ ≫ ψ))).toFunctor.map σ ≫ eqToHom (map_map_total θ ψ z).symm ≫
          (P.map (hom₂ (𝟙 _) ψ)).toFunctor.map i ≫ resIso hP ψ X := by
  have e : hom₂ (k := 1) (l := 1) (𝟙 _) (θ ≫ ψ) =
      hom₂ (k := 1) (l := 1) (𝟙 _) θ ≫ hom₂ (k := 1) (l := 1) (𝟙 _) ψ :=
    Prod.ext (Category.id_comp _).symm rfl
  have hσ := Functor.congr_hom (congrArg Cat.Hom.toFunctor
    ((congrArg P.map e).trans (P.map_comp _ _))) σ
  rw [← cancel_epi ((P.map (hom₂ (𝟙 _) ψ)).toFunctor.map (resIso hP θ Z) ≫
    resIso hP ψ (Z.res θ)), Category.assoc, Category.assoc, resIso_resHom]
  conv_rhs => rw [reassoc_of% map_resIso hP θ ψ Z, IsIso.hom_inv_id_assoc, hσ]
  simp

end Fam

end HigherCat.GammaFibred
