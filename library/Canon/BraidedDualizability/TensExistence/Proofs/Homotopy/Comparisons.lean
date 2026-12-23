import Canon.BraidedDualizability.TensExistence.Proofs.Homotopy.Points
import Canon.TensorCat.TC.Presentation

/-!
# Labelled products as tensor comparisons

A symmetric family of labelled monoidal products of a symmetric monoidal complete fold Segal
space gives, in the monoidal category on points, isomorphisms from the tensor products of the
first two members to the third, natural in the labelled arrows and compatible with the symmetry.

## Main results

* `BraidedDualizability.isSymmetricProduct_map`: the relation along commuting functors.
* `BraidedDualizability.exists_productComparisons`: comparisons from the relation in a diagram.
* `BraidedDualizability.exists_tensorComparisons`
-/

universe u

open CategoryTheory MonoidalCategory HigherCat CategoryTheory.Prod
open TensorCat (IsSymmetricTensorFamily foldMorphism swapMorphism)
open TensorCat.TCPresentation (IsSymmetricProduct)

namespace BraidedDualizability

section Map

variable {W V V₃ W' V' V₃' : Type*} [Category W] [Category V] [Category V₃] [Category W']
  [Category V'] [Category V₃'] {Φ₁ Φ₂ : W ⥤ V} {Φ₃ : W ⥤ V₃} {σ : W ⥤ W}
  {h₁ : ∀ p : W, Φ₁.obj (σ.obj p) = Φ₂.obj p} {h₂ : ∀ p : W, Φ₂.obj (σ.obj p) = Φ₁.obj p}
  {h₃ : ∀ p : W, Φ₃.obj (σ.obj p) = Φ₃.obj p}
  {Ψ₁ Ψ₂ : W' ⥤ V'} {Ψ₃ : W' ⥤ V₃'} {σ' : W' ⥤ W'}
  {k₁ : ∀ p : W', Ψ₁.obj (σ'.obj p) = Ψ₂.obj p} {k₂ : ∀ p : W', Ψ₂.obj (σ'.obj p) = Ψ₁.obj p}
  {k₃ : ∀ p : W', Ψ₃.obj (σ'.obj p) = Ψ₃.obj p}
  {T : Type*} {S : T → T → Type*} {B : Type*} {l r : B → T} {F G : T → V} {K : T → V₃}
  {Fm : ∀ {τ τ' : T}, S τ τ' → (F τ ⟶ F τ')} {Gm : ∀ {τ τ' : T}, S τ τ' → (G τ ⟶ G τ')}
  {Km : ∀ {τ τ' : T}, S τ τ' → (K τ ⟶ K τ')} {Fb : ∀ β : B, G (l β) ⟶ F (r β)}
  {Gb : ∀ β : B, F (l β) ⟶ G (r β)} {Kb : ∀ β : B, K (l β) ⟶ K (r β)}

/-- The relation of labelled products goes along functors that commute with its data. -/
theorem isSymmetricProduct_map (A : W ⥤ W') (Q : V ⥤ V') (Q₃ : V₃ ⥤ V₃')
    (e₁ : Φ₁ ⋙ Q = A ⋙ Ψ₁) (e₂ : Φ₂ ⋙ Q = A ⋙ Ψ₂) (e₃ : Φ₃ ⋙ Q₃ = A ⋙ Ψ₃)
    (eσ : σ ⋙ A = A ⋙ σ')
    (h : IsSymmetricProduct Φ₁ Φ₂ Φ₃ σ h₁ h₂ h₃ l r F G K Fm Gm Km Fb Gb Kb) :
    IsSymmetricProduct Ψ₁ Ψ₂ Ψ₃ σ' k₁ k₂ k₃ l r (fun τ => Q.obj (F τ)) (fun τ => Q.obj (G τ))
      (fun τ => Q₃.obj (K τ)) (fun s => Q.map (Fm s)) (fun s => Q.map (Gm s))
      (fun s => Q₃.map (Km s)) (fun β => Q.map (Fb β)) (fun β => Q.map (Gb β))
      (fun β => Q₃.map (Kb β)) := by
  obtain ⟨t, a, b, c, hs, hb⟩ := h
  let o₁ := fun p : W => Functor.congr_obj e₁ p
  let o₂ := fun p : W => Functor.congr_obj e₂ p
  let o₃ := fun p : W => Functor.congr_obj e₃ p
  refine ⟨fun τ => A.obj (t τ), fun τ => eqToIso (o₁ (t τ)).symm ≪≫ Q.mapIso (a τ),
    fun τ => eqToIso (o₂ (t τ)).symm ≪≫ Q.mapIso (b τ),
    fun τ => eqToIso (o₃ (t τ)).symm ≪≫ Q₃.mapIso (c τ), fun {τ τ'} s => ?_, fun β => ?_⟩
  · obtain ⟨u, q₁, q₂, q₃⟩ := hs s
    have m₁ := Functor.congr_hom e₁.symm u
    have m₂ := Functor.congr_hom e₂.symm u
    have m₃ := Functor.congr_hom e₃.symm u
    simp only [Functor.comp_map] at m₁ m₂ m₃
    refine ⟨A.map u, ?_, ?_, ?_⟩
    · simp [m₁, ← Functor.map_comp, q₁]
    · simp [m₂, ← Functor.map_comp, q₂]
    · simp [m₃, ← Functor.map_comp, q₃]
  · obtain ⟨u, q₁, q₂, q₃⟩ := hb β
    have m₁ := Functor.congr_hom e₁.symm u
    have m₂ := Functor.congr_hom e₂.symm u
    have m₃ := Functor.congr_hom e₃.symm u
    simp only [Functor.comp_map] at m₁ m₂ m₃
    refine ⟨eqToHom (Functor.congr_obj eσ _).symm ≫ A.map u, ?_, ?_, ?_⟩
    · rw [Functor.map_comp, eqToHom_map, m₁]
      simp [← Functor.map_comp, q₁]
      simp [eqToHom_map]
    · rw [Functor.map_comp, eqToHom_map, m₂]
      simp [← Functor.map_comp, q₂]
      simp [eqToHom_map]
    · rw [Functor.map_comp, eqToHom_map, m₃]
      simp [← Functor.map_comp, q₃]
      simp [eqToHom_map]

end Map

section Diagram

variable {P : SegalGamma ⥤ Cat.{u, u}} (hP : SegalDiagram P)

/-- The morphism that folds labelled products is the folding of `⟨2⟩`. -/
theorem foldMorphism_eq_gammaFold : foldMorphism = gammaFold :=
  SegalGamma.hom_ext (by decide)

/-- The folding of `⟨2⟩` does not see the exchange of its two elements. -/
theorem swapMorphism_comp_gammaFold : swapMorphism ≫ gammaFold = gammaFold := by
  rw [← foldMorphism_eq_gammaFold]
  exact TensorCat.swapMorphism_comp_foldMorphism

/-- In a diagram of categories over `Γ` labelled products give natural isomorphisms from tensor
products, compatible with the symmetry. -/
theorem exists_productComparisons {T : Type*} {S : T → T → Type*} {B : Type*} {l r : B → T}
    {F G K : T → gammaLevel P 1} {Fm : ∀ {τ τ' : T}, S τ τ' → (F τ ⟶ F τ')}
    {Gm : ∀ {τ τ' : T}, S τ τ' → (G τ ⟶ G τ')} {Km : ∀ {τ τ' : T}, S τ τ' → (K τ ⟶ K τ')}
    {Fb : ∀ β : B, G (l β) ⟶ F (r β)} {Gb : ∀ β : B, F (l β) ⟶ G (r β)}
    {Kb : ∀ β : B, K (l β) ⟶ K (r β)} {h₁ h₂ h₃}
    (h : IsSymmetricProduct (gammaPr P (SegalGamma.segalMorphism 2 0))
      (gammaPr P (SegalGamma.segalMorphism 2 1)) (gammaPr P gammaFold) (gammaPr P swapMorphism)
      h₁ h₂ h₃ l r F G K Fm Gm Km Fb Gb Kb) :
    letI := hP.monoidalCategory
    letI := hP.symmetricCategory
    ∃ θ : ∀ τ, F τ ⊗ G τ ≅ K τ,
      (∀ {τ τ' : T} (s : S τ τ'), (Fm s ⊗ₘ Gm s) ≫ (θ τ').hom = (θ τ).hom ≫ Km s) ∧
        ∀ β : B, (β_ (F (l β)) (G (l β))).hom ≫ (Fb β ⊗ₘ Gb β) ≫ (θ (r β)).hom =
          (θ (l β)).hom ≫ Kb β := by
  obtain ⟨t, a, b, c, hs, hb⟩ := h
  let := hP.monoidalCategory
  let := hP.symmetricCategory
  let θ : ∀ τ, F τ ⊗ G τ ≅ K τ := fun τ =>
    hP.foldIso SegalDiagram.split₂ (a τ).symm (b τ).symm ≪≫ c τ
  have hθ : ∀ τ, (θ τ).hom =
      hP.fold SegalDiagram.split₂ (a τ).inv (b τ).inv ≫ (c τ).hom := fun τ => rfl
  refine ⟨θ, fun {τ τ'} s => ?_, fun β => ?_⟩
  · obtain ⟨u, q₁, q₂, q₃⟩ := hs s
    rw [hθ, hθ, Category.assoc, ← q₃, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ _) ((hP.map_comp_fold _ _ _ _ _).trans (Eq.trans ?_
      (hP.fold_comp_map _ _ _ u).symm))
    congr 1
    · rw [Iso.eq_inv_comp, ← Category.assoc, ← q₁, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    · rw [Iso.eq_inv_comp, ← Category.assoc, ← q₂, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
  · obtain ⟨e, q₁, q₂, q₃⟩ := hb β
    have s₁ := TensorCat.swapMorphism_comp_segalMorphism_zero
    have s₂ := TensorCat.swapMorphism_comp_segalMorphism_one
    have s₃ := swapMorphism_comp_gammaFold
    have c₃ := hP.fold_comp SegalDiagram.split₂ swapMorphism s₁ s₂ s₃ SegalDiagram.split₂.symm
      (b (l β)).inv (a (l β)).inv
    have m : hP.fold SegalDiagram.split₂ (Fb β ≫ (a (r β)).inv) (Gb β ≫ (b (r β)).inv) =
        hP.fold SegalDiagram.split₂ ((b (l β)).inv ≫ ((SegalDiagram.cmp swapMorphism _ s₁).app
            (t (l β))).hom)
          ((a (l β)).inv ≫ ((SegalDiagram.cmp swapMorphism _ s₂).app (t (l β))).hom) ≫
            (gammaPr P gammaFold).map e := by
      rw [hP.fold_comp_map]
      congr 1
      · rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, q₁, Iso.eq_inv_comp]
        simp [SegalDiagram.cmp, eqToHom_app]
      · rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, q₂, Iso.eq_inv_comp]
        simp [SegalDiagram.cmp, eqToHom_app]
    rw [hθ, hθ, ← Category.assoc (Fb β ⊗ₘ Gb β)]
    refine (congrArg (fun z => _ ≫ z ≫ _) ((hP.map_comp_fold _ _ _ _ _).trans m)).trans ?_
    rw [← c₃, Category.assoc, Category.assoc, Category.assoc, q₃, ← Category.assoc,
      show (β_ (F (l β)) (G (l β))).hom ≫
        hP.fold SegalDiagram.split₂.symm (b (l β)).inv (a (l β)).inv =
          hP.fold SegalDiagram.split₂ (a (l β)).inv (b (l β)).inv from
        hP.braidIso_fold SegalDiagram.split₂ SegalDiagram.split₂.symm _ _]
    simp [SegalDiagram.cmp, eqToHom_app]

end Diagram

variable {m : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (m + 1)}
  (hA : IsSymmetricMonoidalComplete A)

open TensorCat in
/-- Labelled products of a symmetric monoidal complete fold Segal space give, in its monoidal
category on points, natural isomorphisms from tensor products, compatible with the symmetry. -/
theorem exists_tensorComparisons {T : Type*} {S : T → T → Type*} {B : Type*} {l r : B → T}
    {F G K : T → (A.obj (1 : ℕ)).Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (F τ) (F τ')).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (G τ) (G τ')).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (K τ) (K τ')).Obj}
    {Fb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (G (l β)) (F (r β))).Obj}
    {Gb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (F (l β)) (G (r β))).Obj}
    {Kb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (K (l β)) (K (r β))).Obj}
    (h : IsSymmetricTensorFamily A l r F G K Fm Gm Km Fb Gb Kb) :
    letI := (segalDiagram_hoPointsDiagram hA.1).monoidalCategory
    letI := (segalDiagram_hoPointsDiagram hA.1).symmetricCategory
    let Q := hoPointsFunctor hA 1
    ∃ θ : ∀ τ, Q.obj (hoCat.mk (F τ)) ⊗ Q.obj (hoCat.mk (G τ)) ≅ Q.obj (hoCat.mk (K τ)),
      (∀ {τ τ' : T} (s : S τ τ'),
        (Q.map (hoCat.homMk (Fm s)) ⊗ₘ Q.map (hoCat.homMk (Gm s))) ≫ (θ τ').hom =
          (θ τ).hom ≫ Q.map (hoCat.homMk (Km s))) ∧
        ∀ β : B, (β_ (Q.obj (hoCat.mk (F (l β)))) (Q.obj (hoCat.mk (G (l β))))).hom ≫
            (Q.map (hoCat.homMk (Fb β)) ⊗ₘ Q.map (hoCat.homMk (Gb β))) ≫ (θ (r β)).hom =
          (θ (l β)).hom ≫ Q.map (hoCat.homMk (Kb β)) := by
  have s₁ := TensorCat.swapMorphism_comp_segalMorphism_zero
  have s₂ := TensorCat.swapMorphism_comp_segalMorphism_one
  have s₃ := swapMorphism_comp_gammaFold
  have eq : ∀ (g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ))
      (x : gammaLevel (hoPointsDiagram hA.1) 2) (g' : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)),
      swapMorphism ≫ g = g' → (gammaPr (hoPointsDiagram hA.1) g).obj
        ((gammaPr (hoPointsDiagram hA.1) swapMorphism).obj x) =
          (gammaPr (hoPointsDiagram hA.1) g').obj x :=
    fun g x g' e => (Functor.congr_obj (SegalDiagram.pr_comp _ _ e) x).symm
  refine exists_productComparisons (segalDiagram_hoPointsDiagram hA.1)
    (h₁ := fun x => eq _ x _ s₁) (h₂ := fun x => eq _ x _ s₂) (h₃ := fun x => eq _ x _ s₃) ?_
  exact isSymmetricProduct_map (hoPointsFunctor hA 2) (hoPointsFunctor hA 1)
    (hoPointsFunctor hA 1) (hoPointsFunctor_naturality hA _) (hoPointsFunctor_naturality hA _)
    ((congrArg (fun g => hoCat.map (A.map g) ⋙ hoPointsFunctor hA 1)
      foldMorphism_eq_gammaFold).trans
      (hoPointsFunctor_naturality hA _))
    (hoPointsFunctor_naturality hA _) h.2

end BraidedDualizability
