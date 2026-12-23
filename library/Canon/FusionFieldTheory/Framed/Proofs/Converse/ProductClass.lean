/-
The classes of bimodule categories and the monoidal product of a presentation.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Converse.Homotopy
import Canon.FusionFieldTheory.Framed.Proofs.Labels
import Canon.Lemmas.FusionFieldTheory.Converse.UnitExternalProduct

/-!
# External products and the tensor product of classes

For a presentation `P` of a symmetric monoidal complete 3-fold Segal space, the homotopy category
of the underlying space has the monoidal structure of the fold calculus.  In it the classes of
bimodule categories multiply by their external products, along one family of isomorphisms at the
presentations of the Deligne tensor products, and the object of `Vect` is the unit.

* `FusionFieldTheory.exists_foldIso_of_isSymmetricProduct`: products read in a Segal diagram.
* `FusionFieldTheory.exists_productIso`: the classes of external products and, at right unit
  presentations, of products with `Vect`.
* `FusionFieldTheory.nonempty_unitIso`: the unit.
-/

universe w

open CategoryTheory CategoryTheory.Prod MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace
  TensorCat

namespace FusionFieldTheory

/-- A family of products in a diagram of categories with invertible Segal functors is, naturally,
the tensor product of the fold calculus. -/
theorem exists_foldIso_of_isSymmetricProduct {P : SegalGamma ⥤ Cat} (hP : SegalDiagram P)
    {g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)} (hg : g = gammaFold)
    {σ : gammaLevel P 2 ⥤ gammaLevel P 2}
    {h₁ : ∀ p, (gammaPr P (SegalGamma.segalMorphism 2 0)).obj (σ.obj p) =
      (gammaPr P (SegalGamma.segalMorphism 2 1)).obj p}
    {h₂ : ∀ p, (gammaPr P (SegalGamma.segalMorphism 2 1)).obj (σ.obj p) =
      (gammaPr P (SegalGamma.segalMorphism 2 0)).obj p}
    {h₃ : ∀ p, (gammaPr P g).obj (σ.obj p) = (gammaPr P g).obj p}
    {T : Type*} {S : T → T → Type*} {B : Type*} {l r : B → T} {F G K : T → gammaLevel P 1}
    {Fm : ∀ {τ τ' : T}, S τ τ' → (F τ ⟶ F τ')} {Gm : ∀ {τ τ' : T}, S τ τ' → (G τ ⟶ G τ')}
    {Km : ∀ {τ τ' : T}, S τ τ' → (K τ ⟶ K τ')} {Fb : ∀ β : B, G (l β) ⟶ F (r β)}
    {Gb : ∀ β : B, F (l β) ⟶ G (r β)} {Kb : ∀ β : B, K (l β) ⟶ K (r β)}
    (h : TCPresentation.IsSymmetricProduct (gammaPr P (SegalGamma.segalMorphism 2 0))
      (gammaPr P (SegalGamma.segalMorphism 2 1)) (gammaPr P g) σ h₁ h₂ h₃ l r F G K Fm Gm Km
      Fb Gb Kb) :
    ∃ c : ∀ τ, hP.tensorFunctor.obj (F τ, G τ) ≅ K τ, ∀ {τ τ' : T} (s : S τ τ'),
      (c τ).hom ≫ Km s = hP.tensorFunctor.map (Fm s ×ₘ Gm s) ≫ (c τ').hom := by
  subst hg
  obtain ⟨t, a, b, c, hs, -⟩ := h
  refine ⟨fun τ => hP.foldIso SegalDiagram.split₂ (a τ).symm (b τ).symm ≪≫ c τ,
    fun {τ τ'} s => ?_⟩
  obtain ⟨u, ha, hb, hc⟩ := hs s
  have ha' : (a τ).inv ≫ (gammaPr P (SegalGamma.segalMorphism 2 0)).map u =
      Fm s ≫ (a τ').inv := by rw [Iso.inv_comp_eq, ← Category.assoc, ← ha]; simp
  have hb' : (b τ).inv ≫ (gammaPr P (SegalGamma.segalMorphism 2 1)).map u =
      Gm s ≫ (b τ').inv := by rw [Iso.inv_comp_eq, ← Category.assoc, ← hb]; simp
  simp only [SegalDiagram.foldIso, Iso.trans_hom, asIso_hom, Iso.symm_hom, Category.assoc]
  rw [← hc, ← Category.assoc, hP.fold_comp_map, ha', hb', ← hP.map_comp_fold, Category.assoc]

variable {k : Type w} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3}
  (P : TCPresentation k A)

/-- In the homotopy category of a presentation, with the monoidal product of the fold calculus,
one family of isomorphisms at the presentations of the Deligne tensor products makes the class
of an external product the tensor product of the classes.  At right unit presentations it makes
every class commute with tensoring by the object of `Vect`. -/
theorem exists_productIso :
    letI : MonoidalCategory (hoCat (A.obj (1 : ℕ))) :=
      (segalDiagram_hoDiagram P.monoidal).monoidalCategory
    ∃ c : ∀ {C D E : FinTensorCat.{w, w, w + 1} k}, FinTensorCat.Product C D E →
        ((hoCat.mk (P.obj C) : hoCat (A.obj (1 : ℕ))) ⊗ hoCat.mk (P.obj D) ≅
          hoCat.mk (P.obj E)),
      (∀ {C C' D D' E E' : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C C'}
        {N : FinBimodCat k D D'} {Q : FinTensorCat.Product C D E}
        {Q' : FinTensorCat.Product C' D' E'} {R : FinBimodCat k E E'},
        FinBimodCat.ExternalProduct M N Q Q' R →
          (c Q).hom ≫ oneClass P R = (oneClass P M ⊗ₘ oneClass P N) ≫ (c Q').hom) ∧
      ∀ {C D : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k C D)
        {U : FinTensorCat.Product C (FinTensorCat.vect k) C}
        {U' : FinTensorCat.Product D (FinTensorCat.vect k) D},
        U.IsRightUnit → U'.IsRightUnit →
          (c U).hom ≫ oneClass P M =
            oneClass P M ▷ hoCat.mk (P.obj (FinTensorCat.vect k)) ≫ (c U').hom := by
  let hP := segalDiagram_hoDiagram P.monoidal
  obtain ⟨c, hc⟩ := exists_foldIso_of_isSymmetricProduct hP
    (SegalGamma.hom_ext (by decide) : foldMorphism = gammaFold) P.symmetry.2
  let _ : MonoidalCategory (hoCat (A.obj (1 : ℕ))) := hP.monoidalCategory
  have key : ∀ {C C' D D' E E' : FinTensorCat.{w, w, w + 1} k} {M : FinBimodCat k C C'}
      {N : FinBimodCat k D D'} {Q : FinTensorCat.Product C D E}
      {Q' : FinTensorCat.Product C' D' E'} {R : FinBimodCat k E E'},
      FinBimodCat.ExternalProduct M N Q Q' R →
        (c ⟨C, D, E, Q⟩).hom ≫ oneClass P R =
          (oneClass P M ⊗ₘ oneClass P N) ≫ (c ⟨C', D', E', Q'⟩).hom :=
    fun {C C' D D' E E'} {M N Q Q' R} e =>
      hc (τ := ⟨C, D, E, Q⟩) (τ' := ⟨C', D', E', Q'⟩) ⟨M, N, R, e⟩
  refine ⟨fun {C D E} Q => c ⟨C, D, E, Q⟩, key, fun {C D} M {U U'} hU hU' => ?_⟩
  obtain ⟨R, ⟨e⟩, hR⟩ := exists_externalProduct_regular_vect M hU hU'
  exact (congrArg _ ((oneClass_eq_iff P).2 hR)).trans ((key e).trans
    (by rw [oneClass_regular, tensorHom_id]))

/-- The object of `Vect` is the unit of the homotopy category of a presentation. -/
theorem nonempty_unitIso :
    letI : MonoidalCategory (hoCat (A.obj (1 : ℕ))) :=
      (segalDiagram_hoDiagram P.monoidal).monoidalCategory
    Nonempty (𝟙_ (hoCat (A.obj (1 : ℕ))) ≅ hoCat.mk (P.obj (FinTensorCat.vect k))) := by
  let hP := segalDiagram_hoDiagram P.monoidal
  obtain ⟨-, e, he⟩ := P.obj_vect
  obtain ⟨i⟩ := HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj he
  have hu : gammaFromZero = SegalGamma.unitHom (1 : ℕ) := SegalGamma.hom_ext (by decide)
  exact ⟨(gammaPr (hoDiagram A) gammaFromZero).mapIso (hP.zeroIso _ (hoCat.mk e)) ≪≫
    eqToIso (congrArg (fun f => hoCat.mk (objMap (A.map f) e)) hu) ≪≫ i⟩

end FusionFieldTheory
