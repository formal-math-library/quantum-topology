import Canon.CategoryTheory.Monoidal.Module.Presentable

universe w v u

namespace CategoryTheory.Pr

open MonoidalCategory Limits

variable {k : Type w} [CommRing k]

variable (k) in
/-- A functor `F : C ⥤ D ⥤ E ⥤ X` is `k`-linear and cocontinuous in each of its three variables
separately: in the last two for each fixed first variable, and in the first for fixed last two.
This is the source of a 1-morphism out of the threefold Deligne–Kelly product `C ⊠ D ⊠ E`.
Catalogue: qt-def-tensor-category-monoidal-category-in-pr. -/
def IsTrilinearCocontinuous {C D E X : Pr.{w, v, u} k} (F : C ⥤ D ⥤ E ⥤ X) : Prop :=
  (∀ c : C, IsBilinearCocontinuous k (F.obj c)) ∧
    ∀ (d : D) (e : E), ∃ _ : ((F.flip.obj d).flip.obj e).Additive,
      ((F.flip.obj d).flip.obj e).Linear k ∧
        PreservesColimitsOfSize.{v, v} ((F.flip.obj d).flip.obj e)

/-- Precomposition with `ι : C ⥤ D ⥤ E ⥤ P`, sending a 1-morphism `F : P ⟶ X` of `Pr k` to the
functor `(c, d, e) ↦ F (ι c d e)`, and a 2-morphism to its whiskering.
Catalogue: qt-def-tensor-category-monoidal-category-in-pr. -/
@[simps]
def precomp₃ {C D E P : Pr.{w, v, u} k} (ι : C ⥤ D ⥤ E ⥤ P) (X : Pr.{w, v, u} k) :
    (P ⟶ X) ⥤ (C ⥤ D ⥤ E ⥤ X) where
  obj F := ι ⋙ (Functor.whiskeringRight _ _ _).obj
    ((Functor.whiskeringRight _ _ _).obj F.functor)
  map η := Functor.whiskerLeft ι
    ((Functor.whiskeringRight _ _ _).map ((Functor.whiskeringRight _ _ _).map η))

/-- A threefold Deligne–Kelly tensor product `C ⊠ D ⊠ E` of `C D E : Pr k`: an object `pt` with
a functor `ι : C ⥤ D ⥤ E ⥤ pt`, `k`-linear and cocontinuous in each variable, such that for every
`X`, precomposition with `ι` is an equivalence from the groupoid of 1-morphisms `pt ⟶ X` onto the
groupoid of such functors `C ⥤ D ⥤ E ⥤ X` and natural isomorphisms, as for the twofold
`Pr.DeligneKellyTensor`.
Catalogue: qt-def-tensor-category-monoidal-category-in-pr. -/
structure DeligneKellyTensor₃ (C D E : Pr.{w, v, u} k) where
  /-- The tensor product `C ⊠ D ⊠ E`. -/
  pt : Pr.{w, v, u} k
  /-- The universal functor `C ⊗ D ⊗ E → C ⊠ D ⊠ E`. -/
  ι : C ⥤ D ⥤ E ⥤ pt
  isTrilinearCocontinuous : IsTrilinearCocontinuous k ι
  core_full (X : Pr.{w, v, u} k) : (precomp₃ ι X).core.Full
  core_faithful (X : Pr.{w, v, u} k) : (precomp₃ ι X).core.Faithful
  exists_iso (X : Pr.{w, v, u} k) (G : C ⥤ D ⥤ E ⥤ X) (_ : IsTrilinearCocontinuous k G) :
    ∃ F : pt ⟶ X, Nonempty ((precomp₃ ι X).obj F ≅ G)

/-- Out of a threefold Deligne–Kelly product, a natural isomorphism between the restrictions of
two 1-morphisms `F F' : pt ⟶ X` is the restriction of exactly one 2-isomorphism `F ≅ F'`.
Catalogue: qt-def-tensor-category-monoidal-category-in-pr. -/
theorem DeligneKellyTensor₃.existsUnique_iso {C D E : Pr.{w, v, u} k}
    (P : DeligneKellyTensor₃ C D E) {X : Pr.{w, v, u} k} (F F' : P.pt ⟶ X)
    (η : (precomp₃ P.ι X).obj F ≅ (precomp₃ P.ι X).obj F') :
    ∃! θ : F ≅ F', (precomp₃ P.ι X).map θ.hom = η.hom := by
  have := P.core_full X
  have := P.core_faithful X
  obtain ⟨f, hf⟩ := (precomp₃ P.ι X).core.map_surjective (X := ⟨F⟩) (Y := ⟨F'⟩)
    ⟨by exact η⟩
  have hf' : (precomp₃ P.ι X).map f.iso.hom = η.hom := congrArg (fun x => x.iso.hom) hf
  refine ⟨f.iso, hf', fun θ hθ => ?_⟩
  have h : (⟨θ⟩ : (⟨F⟩ : Core (P.pt ⟶ X)) ⟶ ⟨F'⟩) = f :=
    (precomp₃ P.ι X).core.map_injective (Core.hom_ext (hθ.trans hf'.symm))
  exact congrArg CoreHom.iso h

variable (A : Pr.{w, v, u} k) [MonoidalCategory A] [IsTensorCategory k A]

/-- For a tensor category `A` in `Pr k`, the left bracketing `(a, b, c) ↦ (a ⊗ b) ⊗ c` is
`k`-linear and cocontinuous in each of its three variables.
Catalogue: qt-def-tensor-category-monoidal-category-in-pr. -/
theorem isTrilinearCocontinuous_leftAssocTensor :
    IsTrilinearCocontinuous k (bifunctorComp₁₂ (curriedTensor A) (curriedTensor A)) := by
  obtain ⟨h₁, h₂⟩ := IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)
  refine ⟨fun a => ⟨fun b => ?_, fun c => ?_⟩, fun b c => ?_⟩
  · obtain ⟨_, _, _⟩ := h₁ (a ⊗ b)
    exact ⟨inferInstanceAs (tensorLeft (a ⊗ b)).Additive,
      inferInstanceAs ((tensorLeft (a ⊗ b)).Linear k),
      inferInstanceAs (PreservesColimitsOfSize.{v, v} (tensorLeft (a ⊗ b)))⟩
  · obtain ⟨_, _, _⟩ := h₁ a
    obtain ⟨_, _, _⟩ := h₂ c
    exact ⟨inferInstanceAs (tensorLeft a ⋙ tensorRight c).Additive,
      inferInstanceAs ((tensorLeft a ⋙ tensorRight c).Linear k),
      inferInstanceAs (PreservesColimitsOfSize.{v, v} (tensorLeft a ⋙ tensorRight c))⟩
  · obtain ⟨_, _, _⟩ := h₂ b
    obtain ⟨_, _, _⟩ := h₂ c
    exact ⟨inferInstanceAs (tensorRight b ⋙ tensorRight c).Additive,
      inferInstanceAs ((tensorRight b ⋙ tensorRight c).Linear k),
      inferInstanceAs (PreservesColimitsOfSize.{v, v} (tensorRight b ⋙ tensorRight c))⟩

/-- For a tensor category `A` in `Pr k`, the right bracketing `(a, b, c) ↦ a ⊗ (b ⊗ c)` is
`k`-linear and cocontinuous in each of its three variables.
Catalogue: qt-def-tensor-category-monoidal-category-in-pr. -/
theorem isTrilinearCocontinuous_rightAssocTensor :
    IsTrilinearCocontinuous k (bifunctorComp₂₃ (curriedTensor A) (curriedTensor A)) := by
  obtain ⟨h₁, h₂⟩ := IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)
  refine ⟨fun a => ⟨fun b => ?_, fun c => ?_⟩, fun b c => ?_⟩
  · obtain ⟨_, _, _⟩ := h₁ a
    obtain ⟨_, _, _⟩ := h₁ b
    exact ⟨inferInstanceAs (tensorLeft b ⋙ tensorLeft a).Additive,
      inferInstanceAs ((tensorLeft b ⋙ tensorLeft a).Linear k),
      inferInstanceAs (PreservesColimitsOfSize.{v, v} (tensorLeft b ⋙ tensorLeft a))⟩
  · obtain ⟨_, _, _⟩ := h₁ a
    obtain ⟨_, _, _⟩ := h₂ c
    exact ⟨inferInstanceAs (tensorRight c ⋙ tensorLeft a).Additive,
      inferInstanceAs ((tensorRight c ⋙ tensorLeft a).Linear k),
      inferInstanceAs (PreservesColimitsOfSize.{v, v} (tensorRight c ⋙ tensorLeft a))⟩
  · obtain ⟨_, _, _⟩ := h₂ (b ⊗ c)
    exact ⟨inferInstanceAs (tensorRight (b ⊗ c)).Additive,
      inferInstanceAs ((tensorRight (b ⊗ c)).Linear k),
      inferInstanceAs (PreservesColimitsOfSize.{v, v} (tensorRight (b ⊗ c)))⟩

/-- Out of a threefold Deligne–Kelly product `A ⊠ A ⊠ A`, the left bracketing
`(a ⊗ b) ⊗ c` is, up to natural isomorphism, the restriction of a 1-morphism of `Pr k`.
Catalogue: qt-def-tensor-category-monoidal-category-in-pr. -/
theorem exists_leftAssocTensor_hom (P : DeligneKellyTensor₃ A A A) :
    ∃ L : P.pt ⟶ A,
      Nonempty ((precomp₃ P.ι A).obj L ≅ bifunctorComp₁₂ (curriedTensor A) (curriedTensor A)) :=
  P.exists_iso A _ (isTrilinearCocontinuous_leftAssocTensor A)

/-- Out of a threefold Deligne–Kelly product `A ⊠ A ⊠ A`, the right bracketing
`a ⊗ (b ⊗ c)` is, up to natural isomorphism, the restriction of a 1-morphism of `Pr k`.
Catalogue: qt-def-tensor-category-monoidal-category-in-pr. -/
theorem exists_rightAssocTensor_hom (P : DeligneKellyTensor₃ A A A) :
    ∃ R : P.pt ⟶ A,
      Nonempty ((precomp₃ P.ι A).obj R ≅ bifunctorComp₂₃ (curriedTensor A) (curriedTensor A)) :=
  P.exists_iso A _ (isTrilinearCocontinuous_rightAssocTensor A)

omit [IsTensorCategory k A] in
/-- The associator of a tensor category `A` in `Pr k` is a 2-isomorphism of `Pr k`: for any
1-morphisms `L R : A ⊠ A ⊠ A ⟶ A` out of a threefold Deligne–Kelly product whose restrictions are
identified (by `eL`, `eR`) with the two bracketings `(a ⊗ b) ⊗ c` and `a ⊗ (b ⊗ c)`, there is
exactly one 2-isomorphism `L ≅ R` whose restriction is `α_ a b c` at every `a`, `b`, `c` (read
through `eL` and `eR`).
Catalogue: qt-def-tensor-category-monoidal-category-in-pr. -/
theorem associator_existsUnique_iso (P : DeligneKellyTensor₃ A A A) (L R : P.pt ⟶ A)
    (eL : (precomp₃ P.ι A).obj L ≅ bifunctorComp₁₂ (curriedTensor A) (curriedTensor A))
    (eR : (precomp₃ P.ι A).obj R ≅ bifunctorComp₂₃ (curriedTensor A) (curriedTensor A)) :
    ∃! θ : L ≅ R, ∀ a b c : A,
      ((((precomp₃ P.ι A).map θ.hom).app a).app b).app c =
        ((eL.hom.app a).app b).app c ≫ (α_ a b c).hom ≫ ((eR.inv.app a).app b).app c := by
  obtain ⟨θ, hθ, huniq⟩ :=
    P.existsUnique_iso L R (eL ≪≫ curriedAssociatorNatIso A ≪≫ eR.symm)
  refine ⟨θ, fun a b c => ?_, fun θ' hθ' => huniq θ' ?_⟩
  · rw [hθ]
    rfl
  · ext a b c
    rw [hθ' a b c]
    rfl

/-- Together: out of a threefold Deligne–Kelly product `A ⊠ A ⊠ A`, both bracketings are
restrictions of 1-morphisms `L R : A ⊠ A ⊠ A ⟶ A` of `Pr k`, and the associator is the
restriction of exactly one 2-isomorphism `L ≅ R`.
Catalogue: qt-def-tensor-category-monoidal-category-in-pr. -/
theorem exists_associator_iso (P : DeligneKellyTensor₃ A A A) :
    ∃ (L R : P.pt ⟶ A)
      (eL : (precomp₃ P.ι A).obj L ≅ bifunctorComp₁₂ (curriedTensor A) (curriedTensor A))
      (eR : (precomp₃ P.ι A).obj R ≅ bifunctorComp₂₃ (curriedTensor A) (curriedTensor A)),
      ∃! θ : L ≅ R, ∀ a b c : A,
        ((((precomp₃ P.ι A).map θ.hom).app a).app b).app c =
          ((eL.hom.app a).app b).app c ≫ (α_ a b c).hom ≫ ((eR.inv.app a).app b).app c := by
  obtain ⟨L, ⟨eL⟩⟩ := exists_leftAssocTensor_hom A P
  obtain ⟨R, ⟨eR⟩⟩ := exists_rightAssocTensor_hom A P
  exact ⟨L, R, eL, eR, associator_existsUnique_iso A P L R eL eR⟩

end CategoryTheory.Pr
