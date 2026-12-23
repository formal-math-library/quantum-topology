import Canon.BraidedDualizability.TensExistence.Proofs.Homotopy.Comparisons
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.Lemmas.FurtherProofs.CatC.Labels
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.ArrowSquares
import Canon.PrTensor.Presentation.Proofs.Transport.Equivalence
import Canon.PrTensor.Presentation.Proofs.Transport.Squares
import Canon.TensorCat.TC.Presentation.Proofs.ArrowClasses

/-!
# Labels of cells along maps

Labels on the objects, arrows and composition witnesses of a 2-uple simplicial space go along maps
of such spaces, and along Dwyer–Kan equivalences so do the properties that the labels exhaust the
cells and tell them apart.

## Main results

* `FurtherProofs.CatC.IsProductFamily.map`, `FurtherProofs.CatC.IsProductTwo.map`: products.
* `FurtherProofs.CatC.exists_composition_objMap`: composition, natural in the 2-morphisms.
* `FurtherProofs.CatC.exists_isEquivalentObj_objMap`,
  `FurtherProofs.CatC.bijective_homMk_objMap`: exhausting and bijective labels.
-/

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherFusion
open TensorCat (IsHomotopyDiscrete)
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)

universe w

noncomputable section

namespace FurtherProofs.CatC

section Spans

variable {W V₁ V₂ V₃ W' V₁' V₂' V₃' : Type*} [Category W] [Category V₁] [Category V₂]
  [Category V₃] [Category W'] [Category V₁'] [Category V₂'] [Category V₃'] {Φ₁ : W ⥤ V₁}
  {Φ₂ : W ⥤ V₂} {Φ₃ : W ⥤ V₃} {Ψ₁ : W' ⥤ V₁'} {Ψ₂ : W' ⥤ V₂'} {Ψ₃ : W' ⥤ V₃'}
  {T : Type*} {S : T → T → Type*} {t : T → W} {F₁ : T → V₁} {F₂ : T → V₂} {F₃ : T → V₃}
  {m₁ : ∀ {p q : T}, S p q → (F₁ p ⟶ F₁ q)} {m₂ : ∀ {p q : T}, S p q → (F₂ p ⟶ F₂ q)}
  {m₃ : ∀ {p q : T}, S p q → (F₃ p ⟶ F₃ q)}

/-- Objects over which three functors take given values, naturally, go along functors that
commute with these. -/
theorem exists_span_map (R : W ⥤ W') (Q₁ : V₁ ⥤ V₁') (Q₂ : V₂ ⥤ V₂') (Q₃ : V₃ ⥤ V₃')
    (e₁ : Φ₁ ⋙ Q₁ = R ⋙ Ψ₁) (e₂ : Φ₂ ⋙ Q₂ = R ⋙ Ψ₂) (e₃ : Φ₃ ⋙ Q₃ = R ⋙ Ψ₃)
    (h : ∃ (a : ∀ p, Φ₁.obj (t p) ≅ F₁ p) (b : ∀ p, Φ₂.obj (t p) ≅ F₂ p)
      (c : ∀ p, Φ₃.obj (t p) ≅ F₃ p), ∀ {p q : T} (s : S p q), ∃ u : t p ⟶ t q,
        Φ₁.map u ≫ (a q).hom = (a p).hom ≫ m₁ s ∧ Φ₂.map u ≫ (b q).hom = (b p).hom ≫ m₂ s ∧
          Φ₃.map u ≫ (c q).hom = (c p).hom ≫ m₃ s) :
    ∃ (a : ∀ p, Ψ₁.obj (R.obj (t p)) ≅ Q₁.obj (F₁ p))
      (b : ∀ p, Ψ₂.obj (R.obj (t p)) ≅ Q₂.obj (F₂ p))
      (c : ∀ p, Ψ₃.obj (R.obj (t p)) ≅ Q₃.obj (F₃ p)),
      ∀ {p q : T} (s : S p q), ∃ u : R.obj (t p) ⟶ R.obj (t q),
        Ψ₁.map u ≫ (a q).hom = (a p).hom ≫ Q₁.map (m₁ s) ∧
          Ψ₂.map u ≫ (b q).hom = (b p).hom ≫ Q₂.map (m₂ s) ∧
            Ψ₃.map u ≫ (c q).hom = (c p).hom ≫ Q₃.map (m₃ s) := by
  obtain ⟨a, b, c, hs⟩ := h
  refine ⟨fun p => eqToIso (Functor.congr_obj e₁ (t p)).symm ≪≫ Q₁.mapIso (a p),
    fun p => eqToIso (Functor.congr_obj e₂ (t p)).symm ≪≫ Q₂.mapIso (b p),
    fun p => eqToIso (Functor.congr_obj e₃ (t p)).symm ≪≫ Q₃.mapIso (c p),
    fun {p q} s => ?_⟩
  obtain ⟨u, q₁, q₂, q₃⟩ := hs s
  have m₁ := Functor.congr_hom e₁.symm u
  have m₂ := Functor.congr_hom e₂.symm u
  have m₃ := Functor.congr_hom e₃.symm u
  simp only [Functor.comp_map] at m₁ m₂ m₃
  refine ⟨R.map u, ?_, ?_, ?_⟩
  · simp [m₁, ← Functor.map_comp, q₁]
  · simp [m₂, ← Functor.map_comp, q₂]
  · simp [m₃, ← Functor.map_comp, q₃]

end Spans

section Products

variable {n : ℕ} {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)} (φ : A ⟶ A')
  {T : Type*} {S : T → T → Type*} {B : Type*} {l r : B → T}
  {F G K : T → (A.obj (1 : ℕ)).Obj}
  {Fm : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (F τ) (F τ')).Obj}
  {Gm : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (G τ) (G τ')).Obj}
  {Km : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (K τ) (K τ')).Obj}
  {Fb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (G (l β)) (F (r β))).Obj}
  {Gb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (F (l β)) (G (r β))).Obj}
  {Kb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (K (l β)) (K (r β))).Obj}
  {F' G' K' : T → (A'.obj (1 : ℕ)).Obj}
  {Fm' : ∀ {τ τ' : T}, S τ τ' → ((A'.obj (1 : ℕ)).homSpace (F' τ) (F' τ')).Obj}
  {Gm' : ∀ {τ τ' : T}, S τ τ' → ((A'.obj (1 : ℕ)).homSpace (G' τ) (G' τ')).Obj}
  {Km' : ∀ {τ τ' : T}, S τ τ' → ((A'.obj (1 : ℕ)).homSpace (K' τ) (K' τ')).Obj}
  {Fb' : ∀ β : B, ((A'.obj (1 : ℕ)).homSpace (G' (l β)) (F' (r β))).Obj}
  {Gb' : ∀ β : B, ((A'.obj (1 : ℕ)).homSpace (F' (l β)) (G' (r β))).Obj}
  {Kb' : ∀ β : B, ((A'.obj (1 : ℕ)).homSpace (K' (l β)) (K' (r β))).Obj}
  (hF : ∀ τ, objMap (φ.app (1 : ℕ)) (F τ) = F' τ) (hG : ∀ τ, objMap (φ.app (1 : ℕ)) (G τ) = G' τ)
  (hK : ∀ τ, objMap (φ.app (1 : ℕ)) (K τ) = K' τ)
  (hFm : ∀ {τ τ' : T} (s : S τ τ'),
    objMap (homSpaceMapOfEq (φ.app (1 : ℕ)) (hF τ) (hF τ')) (Fm s) = Fm' s)
  (hGm : ∀ {τ τ' : T} (s : S τ τ'),
    objMap (homSpaceMapOfEq (φ.app (1 : ℕ)) (hG τ) (hG τ')) (Gm s) = Gm' s)
  (hKm : ∀ {τ τ' : T} (s : S τ τ'),
    objMap (homSpaceMapOfEq (φ.app (1 : ℕ)) (hK τ) (hK τ')) (Km s) = Km' s)
  (hFb : ∀ β, objMap (homSpaceMapOfEq (φ.app (1 : ℕ)) (hG (l β)) (hF (r β))) (Fb β) = Fb' β)
  (hGb : ∀ β, objMap (homSpaceMapOfEq (φ.app (1 : ℕ)) (hF (l β)) (hG (r β))) (Gb β) = Gb' β)
  (hKb : ∀ β, objMap (homSpaceMapOfEq (φ.app (1 : ℕ)) (hK (l β)) (hK (r β))) (Kb β) = Kb' β)

include hFm hGm hKm hFb hGb hKb

/-- Products go along maps, to named images. -/
theorem IsProductFamily.map (h : IsProductFamily A l r F G K Fm Gm Km Fb Gb Kb) :
    IsProductFamily A' l r F' G' K' Fm' Gm' Km' Fb' Gb' Kb' := by
  obtain rfl : F' = fun τ => objMap (φ.app (1 : ℕ)) (F τ) := funext fun τ => (hF τ).symm
  obtain rfl : G' = fun τ => objMap (φ.app (1 : ℕ)) (G τ) := funext fun τ => (hG τ).symm
  obtain rfl : K' = fun τ => objMap (φ.app (1 : ℕ)) (K τ) := funext fun τ => (hK τ).symm
  have e : ∀ {i j : SegalGamma} (g : i ⟶ j),
      hoCat.map (A.map g) ⋙ hoCat.map (φ.app j) = hoCat.map (φ.app i) ⋙ hoCat.map (A'.map g) :=
    fun g => by rw [← hoCat.map_comp, φ.naturality, hoCat.map_comp]
  unfold IsProductFamily at h ⊢
  have := BraidedDualizability.isSymmetricProduct_map (hoCat.map (φ.app (2 : ℕ)))
    (hoCat.map (φ.app (1 : ℕ))) (hoCat.map (φ.app (1 : ℕ))) (e _) (e _) (e _) (e _)
    (k₁ := TensorCat.hoCat_map_swapMorphism_segalMorphism_zero A')
    (k₂ := TensorCat.hoCat_map_swapMorphism_segalMorphism_one A')
    (k₃ := TensorCat.hoCat_map_swapMorphism_foldMorphism A') h
  simp only [hoCat.map_map_homMk] at this
  simp only [← hFm, ← hGm, ← hKm, ← hFb, ← hGb, ← hKb]
  exact this

end Products

section Classes

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{w} (n + 1)} (f : X ⟶ Y)

/-- Maps send labels of identities to labels of identities. -/
theorem homMk_objMap_eq_id {x : X.Obj} {a : (X.homSpace x x).Obj}
    (h : hoCat.homMk a = 𝟙 (hoCat.mk x)) :
    hoCat.homMk (objMap (homSpaceMap f x x) a) = 𝟙 (hoCat.mk (objMap f x)) := by
  rw [← hoCat.map_map_homMk, h]
  exact CategoryTheory.Functor.map_id _ _

/-- Maps send labels of composites to labels of composites. -/
theorem homMk_objMap_comp {x y z : X.Obj} {a : (X.homSpace x y).Obj} {b : (X.homSpace y z).Obj}
    {c : (X.homSpace x z).Obj} (h : hoCat.homMk a ≫ hoCat.homMk b = hoCat.homMk c) :
    hoCat.homMk (objMap (homSpaceMap f x y) a) ≫ hoCat.homMk (objMap (homSpaceMap f y z) b) =
      hoCat.homMk (objMap (homSpaceMap f x z) c) := by
  rw [← hoCat.map_map_homMk, ← hoCat.map_map_homMk, ← hoCat.map_map_homMk, ← h]
  exact (CategoryTheory.Functor.map_comp _ _ _).symm

variable {f}

/-- Dwyer–Kan equivalences preserve families that exhaust the objects up to equivalence. -/
theorem exists_isEquivalentObj_objMap (hY : IsNFoldSegal Y) (hf : IsDwyerKanEquivalence f)
    {ι : Sort*} {l : ι → X.Obj} (h : ∀ x, ∃ i, IsEquivalentObj X (l i) x) (y : Y.Obj) :
    ∃ i, IsEquivalentObj Y (objMap f (l i)) y := by
  obtain ⟨x, hx⟩ := hf.1 y
  obtain ⟨i, hi⟩ := h x
  exact ⟨i, (IsEquivalentObj.map f hi).trans_of_isNFoldSegal hY hx⟩

/-- Dwyer–Kan equivalences preserve bijective labellings of classes of arrows. -/
theorem bijective_homMk_objMap (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y)
    (hf : IsDwyerKanEquivalence f) {x y : X.Obj} {ι : Sort*} {l : ι → (X.homSpace x y).Obj}
    (h : Function.Bijective fun i => hoCat.homMk (l i)) :
    Function.Bijective fun i => hoCat.homMk (objMap (homSpaceMap f x y) (l i)) := by
  have := HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal hX hY f hf
  have e : (fun i => hoCat.homMk (objMap (homSpaceMap f x y) (l i))) =
      (hoCat.map f).map ∘ fun i => hoCat.homMk (l i) :=
    funext fun i => (hoCat.map_map_homMk f (l i)).symm
  rw [e]
  exact ((Functor.FullyFaithful.ofFullyFaithful (hoCat.map f)).map_bijective _ _).comp h

/-- Dwyer–Kan equivalences preserve labels of arrows with homotopy discrete spaces of arrows between
them. -/
theorem isHomotopyDiscrete_objMap {X Y : NUpleSimplicialSpace.{w} 1} {f : X ⟶ Y}
    (hf : IsDwyerKanEquivalence f) {x y : X.Obj} (h : IsHomotopyDiscrete (X.homSpace x y).core) :
    IsHomotopyDiscrete (Y.homSpace (objMap f x) (objMap f y)).core :=
  BraidedDualizability.Transport.isHomotopyDiscrete_of_source (hf.2 x y) h

end Classes

section Composition

variable {X Y : NUpleSimplicialSpace.{w} 2} (f : X ⟶ Y) {x y z : X.Obj} {P Q : Type*}
  [Quiver P] [Quiver Q] {F : P → (X.homSpace x y).Obj} {G : Q → (X.homSpace y z).Obj}
  {H : P × Q → (X.homSpace x z).Obj}
  {Fm : ∀ {p q : P}, (p ⟶ q) → ((X.homSpace x y).homSpace (F p) (F q)).Obj}
  {Gm : ∀ {p q : Q}, (p ⟶ q) → ((X.homSpace y z).homSpace (G p) (G q)).Obj}
  {Hm : ∀ {p q : P × Q}, (p.1 ⟶ q.1) → (p.2 ⟶ q.2) →
    ((X.homSpace x z).homSpace (H p) (H q)).Obj}

/-- Maps preserve witnesses of natural composition. -/
theorem exists_composition_objMap (h : ∃ (t : P × Q → (X.compSpace x y z).Obj)
      (a : ∀ p, (hoCat.map (X.compFirst _ _ _)).obj (hoCat.mk (t p)) ≅ hoCat.mk (F p.1))
      (b : ∀ p, (hoCat.map (X.compSecond _ _ _)).obj (hoCat.mk (t p)) ≅ hoCat.mk (G p.2))
      (c : ∀ p, (hoCat.map (X.compComposite _ _ _)).obj (hoCat.mk (t p)) ≅ hoCat.mk (H p)),
      ∀ {p q : P × Q} (η : p.1 ⟶ q.1) (θ : p.2 ⟶ q.2), ∃ u : hoCat.mk (t p) ⟶ hoCat.mk (t q),
        (hoCat.map (X.compFirst _ _ _)).map u ≫ (a q).hom = (a p).hom ≫ hoCat.homMk (Fm η) ∧
        (hoCat.map (X.compSecond _ _ _)).map u ≫ (b q).hom = (b p).hom ≫ hoCat.homMk (Gm θ) ∧
        (hoCat.map (X.compComposite _ _ _)).map u ≫ (c q).hom =
          (c p).hom ≫ hoCat.homMk (Hm η θ)) :
    ∃ (t : P × Q → (Y.compSpace (objMap f x) (objMap f y) (objMap f z)).Obj)
      (a : ∀ p, (hoCat.map (Y.compFirst _ _ _)).obj (hoCat.mk (t p)) ≅
        hoCat.mk (objMap (homSpaceMap f x y) (F p.1)))
      (b : ∀ p, (hoCat.map (Y.compSecond _ _ _)).obj (hoCat.mk (t p)) ≅
        hoCat.mk (objMap (homSpaceMap f y z) (G p.2)))
      (c : ∀ p, (hoCat.map (Y.compComposite _ _ _)).obj (hoCat.mk (t p)) ≅
        hoCat.mk (objMap (homSpaceMap f x z) (H p))),
      ∀ {p q : P × Q} (η : p.1 ⟶ q.1) (θ : p.2 ⟶ q.2), ∃ u : hoCat.mk (t p) ⟶ hoCat.mk (t q),
        (hoCat.map (Y.compFirst _ _ _)).map u ≫ (a q).hom =
            (a p).hom ≫ hoCat.homMk (objMap (homSpaceMap (homSpaceMap f x y) _ _) (Fm η)) ∧
          (hoCat.map (Y.compSecond _ _ _)).map u ≫ (b q).hom =
            (b p).hom ≫ hoCat.homMk (objMap (homSpaceMap (homSpaceMap f y z) _ _) (Gm θ)) ∧
          (hoCat.map (Y.compComposite _ _ _)).map u ≫ (c q).hom =
            (c p).hom ≫ hoCat.homMk (objMap (homSpaceMap (homSpaceMap f x z) _ _) (Hm η θ)) := by
  obtain ⟨t, a, b, c, h⟩ := h
  have e₁ : hoCat.map (X.compFirst x y z) ⋙ hoCat.map (homSpaceMap f x y) =
      hoCat.map (compSpaceMap f x y z) ⋙ hoCat.map (Y.compFirst _ _ _) := by
    rw [← hoCat.map_comp, ← hoCat.map_comp, compSpaceMap_comp_compFirst]
  have e₂ : hoCat.map (X.compSecond x y z) ⋙ hoCat.map (homSpaceMap f y z) =
      hoCat.map (compSpaceMap f x y z) ⋙ hoCat.map (Y.compSecond _ _ _) := by
    rw [← hoCat.map_comp, ← hoCat.map_comp, compSpaceMap_comp_compSecond]
  have e₃ : hoCat.map (X.compComposite x y z) ⋙ hoCat.map (homSpaceMap f x z) =
      hoCat.map (compSpaceMap f x y z) ⋙ hoCat.map (Y.compComposite _ _ _) := by
    rw [← hoCat.map_comp, ← hoCat.map_comp, compSpaceMap_comp_compComposite]
  have key := exists_span_map (hoCat.map (compSpaceMap f x y z)) _ _ _ e₁ e₂ e₃
    (S := fun p q : P × Q => (p.1 ⟶ q.1) × (p.2 ⟶ q.2)) ⟨a, b, c, fun s => h s.1 s.2⟩
  simp only [hoCat.map_map_homMk] at key
  obtain ⟨a, b, c, key⟩ := key
  exact ⟨fun p => objMap (compSpaceMap f x y z) (t p), a, b, c, fun η θ => key (η, θ)⟩

end Composition

/-- The map between the 2-uple simplicial spaces of cells that a natural transformation gives. -/
abbrev catCCellsMap {K K' : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (i : K ⟶ K') :
    catCCells K ⟶ catCCells K' :=
  i.app (1 : ℕ)

/-- Products of labelled 2-morphisms go along maps. -/
theorem IsProductTwo.map {K K' : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2} (i : K ⟶ K')
    {obj : CatCObj → (catCCells K).Obj}
    {one : ∀ {A B : CatCObj}, (A ⟶ B) → ((catCCells K).homSpace (obj A) (obj B)).Obj}
    {two : ∀ {A B : CatCObj} {F G : A ⟶ B},
      (F ⟶ G) → (((catCCells K).homSpace (obj A) (obj B)).homSpace (one F) (one G)).Obj}
    (h : IsProductTwo (K ⋙ arrowsFunctor 1)
      (fun {A B} F => objMap (homSpaceArrow _ (obj A) (obj B)) (one F))
      (fun {A B} {_ _} η => objMap (homSpaceMap (homSpaceArrow _ (obj A) (obj B)) _ _) (two η))) :
    IsProductTwo (K' ⋙ arrowsFunctor 1)
      (fun {A B} F => objMap (homSpaceArrow _ (objMap (catCCellsMap i) (obj A))
        (objMap (catCCellsMap i) (obj B))) (objMap (homSpaceMap (catCCellsMap i) _ _) (one F)))
      (fun {A B} {_ _} η => objMap (homSpaceMap (homSpaceArrow _ (objMap (catCCellsMap i) (obj A))
        (objMap (catCCellsMap i) (obj B))) _ _)
          (objMap (homSpaceMap (homSpaceMap (catCCellsMap i) _ _) _ _) (two η))) := by
  have q := fun A B : CatCObj =>
    (BraidedDualizability.BrTensModel.homSpaceMapOfEq_homSpaceArrow (catCCellsMap i)
      (rfl : _ = objMap (catCCellsMap i) (obj A)) (rfl : _ = objMap (catCCellsMap i) (obj B))).symm
  intro τ τ'
  exact IsProductFamily.map (Functor.whiskerRight i (arrowsFunctor 1))
    (fun p => BraidedDualizability.Transport.objMap_objMap_of_comm (q _ _) _)
    (fun p => BraidedDualizability.Transport.objMap_objMap_of_comm (q _ _) _)
    (fun p => BraidedDualizability.Transport.objMap_objMap_of_comm (q _ _) _)
    (fun s => BraidedDualizability.Transport.objMap_homSpaceMapOfEq_of_comm (q _ _) _)
    (fun s => BraidedDualizability.Transport.objMap_homSpaceMapOfEq_of_comm (q _ _) _)
    (fun s => BraidedDualizability.Transport.objMap_homSpaceMapOfEq_of_comm (q _ _) _)
    (fun b => b.elim) (fun b => b.elim) (fun b => b.elim) (h τ τ')

end FurtherProofs.CatC

end
