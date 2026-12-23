/-
Additive functors out of a category in which every object is a retract of a finite sum of
objects coming from a full subcategory: precomposition with the inclusion is fully faithful on
them. The retract is written without biproducts, as finitely many `a j : P ⟶ ι X_j` and
`b j : ι X_j ⟶ P` with `∑ j, a j ≫ b j = 𝟙 P`.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts

namespace CategoryTheory.Functor

open Limits

variable {C : Type*} [Category C] {E : Type*} [Category E] [Preadditive E]
  {D : Type*} [Category D] [Preadditive D] (ι : C ⥤ E)

/-- A natural transformation out of an additive functor is determined by its components at the
objects `ι X`, when every object is a retract of a finite sum of such objects. -/
theorem natTrans_ext_of_sum_comp_eq_id {G G' : E ⥤ D} [G.Additive]
    (h : ∀ P : E, ∃ (J : Type) (_ : Fintype J) (X : J → C) (a : ∀ j, P ⟶ ι.obj (X j))
      (b : ∀ j, ι.obj (X j) ⟶ P), ∑ j, a j ≫ b j = 𝟙 P)
    {τ τ' : G ⟶ G'} (hτ : ∀ X : C, τ.app (ι.obj X) = τ'.app (ι.obj X)) : τ = τ' := by
  ext P
  obtain ⟨J, _, X, a, b, hab⟩ := h P
  have key : ∀ σ : G ⟶ G', σ.app P = ∑ j, G.map (a j) ≫ σ.app (ι.obj (X j)) ≫ G'.map (b j) := by
    intro σ
    calc σ.app P = G.map (∑ j, a j ≫ b j) ≫ σ.app P := by rw [hab, G.map_id, Category.id_comp]
      _ = ∑ j, G.map (a j) ≫ σ.app (ι.obj (X j)) ≫ G'.map (b j) := by
          rw [G.map_sum, Preadditive.sum_comp]
          exact Finset.sum_congr rfl fun j _ => by
            rw [G.map_comp, Category.assoc, σ.naturality]
  rw [key τ, key τ']
  exact Finset.sum_congr rfl fun j _ => by rw [hτ]

/-- Every natural transformation between the restrictions along a full `ι` of two additive
functors comes from a natural transformation between them, when every object is a retract of a
finite sum of objects `ι X`. -/
theorem exists_natTrans_whiskerLeft_eq [ι.Full] {G G' : E ⥤ D} [G.Additive] [G'.Additive]
    (h : ∀ P : E, ∃ (J : Type) (_ : Fintype J) (X : J → C) (a : ∀ j, P ⟶ ι.obj (X j))
      (b : ∀ j, ι.obj (X j) ⟶ P), ∑ j, a j ≫ b j = 𝟙 P)
    (σ : ι ⋙ G ⟶ ι ⋙ G') : ∃ τ : G ⟶ G', Functor.whiskerLeft ι τ = σ := by
  choose J hJ X a b hab using h
  have nat : ∀ {P Q : E} (f : P ⟶ Q),
      G.map f ≫ ∑ j, G.map (a Q j) ≫ σ.app (X Q j) ≫ G'.map (b Q j) =
        (∑ i, G.map (a P i) ≫ σ.app (X P i) ≫ G'.map (b P i)) ≫ G'.map f := by
    intro P Q f
    have h₁ : ∀ j, G.map (f ≫ a Q j) ≫ σ.app (X Q j) =
        ∑ i, G.map (a P i) ≫ σ.app (X P i) ≫ G'.map (b P i ≫ f ≫ a Q j) := by
      intro j
      have hf : G.map (f ≫ a Q j) =
          ∑ i, G.map (a P i) ≫ G.map (ι.map (ι.preimage (b P i ≫ f ≫ a Q j))) := by
        simp only [ι.map_preimage, ← G.map_comp, ← G.map_sum]
        congr 1
        calc f ≫ a Q j = (∑ i, a P i ≫ b P i) ≫ f ≫ a Q j := by rw [hab P, Category.id_comp]
          _ = ∑ i, a P i ≫ b P i ≫ f ≫ a Q j := by
              rw [Preadditive.sum_comp]
              exact Finset.sum_congr rfl fun i _ => Category.assoc _ _ _
      rw [hf, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hn := σ.naturality (ι.preimage (b P i ≫ f ≫ a Q j))
      simp only [Functor.comp_map, ι.map_preimage] at hn
      rw [Category.assoc, ι.map_preimage, hn]
    calc G.map f ≫ ∑ j, G.map (a Q j) ≫ σ.app (X Q j) ≫ G'.map (b Q j)
        = ∑ j, (G.map (f ≫ a Q j) ≫ σ.app (X Q j)) ≫ G'.map (b Q j) := by
          rw [Preadditive.comp_sum]
          exact Finset.sum_congr rfl fun j _ => by simp only [G.map_comp, Category.assoc]
      _ = ∑ j, ∑ i, G.map (a P i) ≫ σ.app (X P i) ≫ G'.map ((b P i ≫ f) ≫ a Q j ≫ b Q j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [h₁ j, Preadditive.sum_comp]
          exact Finset.sum_congr rfl fun i _ => by simp only [G'.map_comp, Category.assoc]
      _ = ∑ i, G.map (a P i) ≫ σ.app (X P i) ≫ G'.map (b P i ≫ f) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, ← G'.map_sum,
            ← Preadditive.comp_sum, hab Q, Category.comp_id]
      _ = (∑ i, G.map (a P i) ≫ σ.app (X P i) ≫ G'.map (b P i)) ≫ G'.map f := by
          rw [Preadditive.sum_comp]
          exact Finset.sum_congr rfl fun i _ => by simp only [G'.map_comp, Category.assoc]
  refine ⟨{ app := fun P => ∑ j, G.map (a P j) ≫ σ.app (X P j) ≫ G'.map (b P j)
            naturality := fun P Q f => nat f }, ?_⟩
  ext Y
  change ∑ j, G.map (a (ι.obj Y) j) ≫ σ.app (X (ι.obj Y) j) ≫ G'.map (b (ι.obj Y) j) = σ.app Y
  have h₂ : ∀ j, G.map (a (ι.obj Y) j) ≫ σ.app (X (ι.obj Y) j) =
      σ.app Y ≫ G'.map (a (ι.obj Y) j) := by
    intro j
    have hn := σ.naturality (ι.preimage (a (ι.obj Y) j))
    simpa only [Functor.comp_map, ι.map_preimage] using hn
  calc ∑ j, G.map (a (ι.obj Y) j) ≫ σ.app (X (ι.obj Y) j) ≫ G'.map (b (ι.obj Y) j)
      = ∑ j, σ.app Y ≫ G'.map (a (ι.obj Y) j ≫ b (ι.obj Y) j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Category.assoc, h₂ j, Category.assoc, G'.map_comp]
    _ = σ.app Y := by
        rw [← Preadditive.comp_sum, ← G'.map_sum, hab (ι.obj Y), G'.map_id]
        exact Category.comp_id _

/-- Two additive functors whose restrictions along a full `ι` are isomorphic are isomorphic, by a
unique isomorphism restricting to the given one, when every object is a retract of a finite sum
of objects `ι X`. -/
theorem existsUnique_iso_whiskerLeft_eq [ι.Full] {G G' : E ⥤ D} [G.Additive] [G'.Additive]
    (h : ∀ P : E, ∃ (J : Type) (_ : Fintype J) (X : J → C) (a : ∀ j, P ⟶ ι.obj (X j))
      (b : ∀ j, ι.obj (X j) ⟶ P), ∑ j, a j ≫ b j = 𝟙 P)
    (σ : ι ⋙ G ≅ ι ⋙ G') : ∃! β : G ≅ G', Functor.whiskerLeft ι β.hom = σ.hom := by
  obtain ⟨τ, hτ⟩ := exists_natTrans_whiskerLeft_eq ι h σ.hom
  obtain ⟨τ', hτ'⟩ := exists_natTrans_whiskerLeft_eq ι h σ.inv
  have app : ∀ {H H' : E ⥤ D} (ρ : H ⟶ H') (ρ' : ι ⋙ H ⟶ ι ⋙ H'),
      Functor.whiskerLeft ι ρ = ρ' → ∀ X, ρ.app (ι.obj X) = ρ'.app X :=
    fun ρ ρ' hρ X => congrArg (fun t => t.app X) hρ
  refine ⟨⟨τ, τ', ?_, ?_⟩, hτ, fun β hβ => ?_⟩
  · refine natTrans_ext_of_sum_comp_eq_id ι h fun X => ?_
    rw [NatTrans.comp_app, app τ _ hτ, app τ' _ hτ', NatTrans.id_app]
    exact congrArg (fun t => t.app X) σ.hom_inv_id
  · refine natTrans_ext_of_sum_comp_eq_id ι h fun X => ?_
    rw [NatTrans.comp_app, app τ _ hτ, app τ' _ hτ', NatTrans.id_app]
    exact congrArg (fun t => t.app X) σ.inv_hom_id
  · refine Iso.ext (natTrans_ext_of_sum_comp_eq_id ι h fun X => ?_)
    rw [app β.hom _ hβ, app τ _ hτ]

/-- An additive functor between linear categories is linear as soon as it sends the scalar
multiples of the identities of the objects `ι X` to the same multiples of identities, when every
object is a retract of a finite sum of objects `ι X`. -/
theorem map_smul_of_sum_comp_eq_id {R : Type*} [Semiring R] [Linear R E] [Linear R D]
    {G : E ⥤ D} [G.Additive]
    (h : ∀ P : E, ∃ (J : Type) (_ : Fintype J) (X : J → C) (a : ∀ j, P ⟶ ι.obj (X j))
      (b : ∀ j, ι.obj (X j) ⟶ P), ∑ j, a j ≫ b j = 𝟙 P)
    (hG : ∀ (r : R) (X : C), G.map (r • 𝟙 (ι.obj X)) = r • 𝟙 (G.obj (ι.obj X)))
    {P Q : E} (f : P ⟶ Q) (r : R) : G.map (r • f) = r • G.map f := by
  let τ₁ : G ⟶ G :=
    { app := fun P => r • 𝟙 (G.obj P)
      naturality := fun P Q f => by
        rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp] }
  let τ₂ : G ⟶ G :=
    { app := fun P => G.map (r • 𝟙 P)
      naturality := fun P Q f => by
        rw [← G.map_comp, ← G.map_comp, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
          Category.id_comp] }
  have h₁₂ : τ₂ = τ₁ := natTrans_ext_of_sum_comp_eq_id ι h fun X => hG r X
  calc G.map (r • f) = G.map f ≫ τ₂.app Q := by
        change _ = G.map f ≫ G.map (r • 𝟙 Q)
        rw [← G.map_comp, Linear.comp_smul, Category.comp_id]
    _ = r • G.map f := by
        rw [h₁₂]
        change G.map f ≫ (r • 𝟙 (G.obj Q)) = _
        rw [Linear.comp_smul, Category.comp_id]

/-- An additive functor is full if it is full on the objects `ι X` and every object is a retract of
a finite sum of them. -/
theorem full_of_sum_comp_eq_id (F : E ⥤ D) [F.Additive] [(ι ⋙ F).Full]
    (h : ∀ P : E, ∃ (J : Type) (_ : Fintype J) (X : J → C) (a : ∀ j, P ⟶ ι.obj (X j))
      (b : ∀ j, ι.obj (X j) ⟶ P), ∑ j, a j ≫ b j = 𝟙 P) : F.Full := by
  refine ⟨fun {P Q} g => ?_⟩
  obtain ⟨J, _, X, a, b, hP⟩ := h P
  obtain ⟨J', _, Y, c, d, hQ⟩ := h Q
  choose t ht using fun i j => (ι ⋙ F).map_surjective (F.map (b i) ≫ g ≫ F.map (c j))
  refine ⟨∑ i, ∑ j, a i ≫ ι.map (t i j) ≫ d j, ?_⟩
  simp only [Functor.map_sum, Functor.map_comp]
  simp only [← Functor.comp_map, ht, Category.assoc, ← Preadditive.comp_sum]
  simp only [← F.map_comp, ← F.map_sum, hQ, F.map_id, Category.comp_id]
  simp only [← F.map_comp_assoc, ← Preadditive.sum_comp, ← F.map_sum, hP, F.map_id,
    Category.id_comp]

/-- An additive functor is faithful if it is faithful on the objects `ι X`, for a full `ι`, and
every object is a retract of a finite sum of them. -/
theorem faithful_of_sum_comp_eq_id [ι.Full] (F : E ⥤ D) [F.Additive] [(ι ⋙ F).Faithful]
    (h : ∀ P : E, ∃ (J : Type) (_ : Fintype J) (X : J → C) (a : ∀ j, P ⟶ ι.obj (X j))
      (b : ∀ j, ι.obj (X j) ⟶ P), ∑ j, a j ≫ b j = 𝟙 P) : F.Faithful := by
  refine ⟨fun {P Q f g} hfg => ?_⟩
  obtain ⟨J, _, X, a, b, hP⟩ := h P
  obtain ⟨J', _, Y, c, d, hQ⟩ := h Q
  have key : ∀ i j, b i ≫ f ≫ c j = b i ≫ g ≫ c j := fun i j => by
    obtain ⟨s, hs⟩ := ι.map_surjective (b i ≫ f ≫ c j)
    obtain ⟨t, ht⟩ := ι.map_surjective (b i ≫ g ≫ c j)
    have : (ι ⋙ F).map s = (ι ⋙ F).map t := by
      simp only [Functor.comp_map, hs, ht, Functor.map_comp, hfg]
    rw [← hs, ← ht, (ι ⋙ F).map_injective this]
  have hsum : ∀ f : P ⟶ Q, ∑ i, ∑ j, a i ≫ (b i ≫ f ≫ c j) ≫ d j = f := fun f => by
    simp only [Category.assoc, ← Preadditive.comp_sum, hQ, Category.comp_id]
    simp only [← Category.assoc, ← Preadditive.sum_comp, hP, Category.id_comp]
  rw [← hsum f, ← hsum g]
  simp only [key]

/-- A fully faithful additive functor on a category with finite direct sums and split idempotents
takes up to isomorphism all retracts of finite sums of its values. -/
theorem essImage_of_sum_comp_eq_id [HasFiniteBiproducts E] [IsIdempotentComplete E] (F : E ⥤ D)
    [F.Additive] [F.Full] [F.Faithful] {Z : D} {J : Type} [Fintype J] {A : J → E}
    {a : ∀ j, Z ⟶ F.obj (A j)} {b : ∀ j, F.obj (A j) ⟶ Z} (h : ∑ j, a j ≫ b j = 𝟙 Z) :
    F.essImage Z := by
  classical
  let s : Z ⟶ F.obj (⨁ A) := ∑ j, a j ≫ F.map (biproduct.ι A j)
  let r : F.obj (⨁ A) ⟶ Z := ∑ j, F.map (biproduct.π A j) ≫ b j
  have hsr : s ≫ r = 𝟙 Z := by
    simp only [s, r, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc,
      ← F.map_comp_assoc]
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [biproduct.ι_π_ne _ hj]
    · simp
  obtain ⟨e, he⟩ := F.map_surjective (r ≫ s)
  have hee : e ≫ e = e := F.map_injective (by
    rw [F.map_comp, he, Category.assoc, reassoc_of% hsr])
  obtain ⟨Y, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split _ e hee
  refine ⟨Y, ⟨⟨F.map i ≫ r, s ≫ F.map p, ?_, ?_⟩⟩⟩
  · rw [Category.assoc, ← Category.assoc r, ← he, ← F.map_comp, ← F.map_comp, ← hpi]
    simp [hip]
  · rw [Category.assoc, ← F.map_comp_assoc, hpi, he]
    simp [hsr]

end CategoryTheory.Functor
