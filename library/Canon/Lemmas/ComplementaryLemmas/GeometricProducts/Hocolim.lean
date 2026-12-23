import Canon.Lemmas.ComplementaryLemmas.GeometricProducts.Shifted

/-!
# Laws of the products of homotopy colimits of fixed points

The products of the homotopy colimits of the spectra `F (X(- ⊕ Vᵢ))` have the algebraic properties
of a bimorphism, are natural in the spectra and commute with the group that acts through the
representations.
-/

namespace ComplementaryLemmas.GeometricProducts

universe u v w

open CategoryTheory OrthogonalSpectrum Module
open scoped RealInnerProductSpace Matrix

noncomputable section

variable {G : Type v} [Group G] {K : Type w} [CommGroup K] (ι : G →* K) {J : Type u}
  [SmallCategory J] {V : J ⥤ Action EuclideanSpaceCat.{u} K} (S : DirectSums V)
  {F : GSpectrum.{u} G ⥤ OrthogonalSpectrum.{u}} (μ : ProductFunctor F)
  {X Y Z : GSpectrum.{u} G} (b : GBimorphism X Y Z) {n m k : ℕ} (h : n + m = k)

/-- On the terms the products are those of the spectra `F (X(- ⊕ Vᵢ))`. -/
theorem hocolimProduct_inclusion (i j : J) (x : (F.obj (shiftedBy ι (V.obj i) X)).X n)
    (y : (F.obj (shiftedBy ι (V.obj j) Y)).X m) :
    hocolimProduct ι S μ b h
      ((spectrumHocolim.inclusion ((V ⋙ shiftedValue ι F).flip.obj X ⋙ Action.forget _ _) i).f n x)
      ((spectrumHocolim.inclusion ((V ⋙ shiftedValue ι F).flip.obj Y ⋙ Action.forget _ _) j).f m
        y) = (spectrumHocolim.inclusion ((V ⋙ shiftedValue ι F).flip.obj Z ⋙ Action.forget _ _)
      (S.add.obj (i, j))).f k ((μ.mul (shiftedProduct ι (S.embedding i j) b)).map n m k h x y) :=
  spectrumHocolim.pairing_inclusion (levelPairing ι S μ b h) i j x y

theorem hocolimProduct_base_left (y : ((hocolimShift ι F V).obj Y).V.X m) :
    hocolimProduct ι S μ b h (((hocolimShift ι F V).obj X).V.base n) y =
      ((hocolimShift ι F V).obj Z).V.base k := rfl

theorem hocolimProduct_base_right (x : ((hocolimShift ι F V).obj X).V.X n) :
    hocolimProduct ι S μ b h x (((hocolimShift ι F V).obj Y).V.base m) =
      ((hocolimShift ι F V).obj Z).V.base k :=
  spectrumHocolim.pairing_base_right (levelPairing ι S μ b h) x

theorem hocolimProduct_act (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (B : Matrix.orthogonalGroup (Fin m) ℝ) (C : Matrix.orthogonalGroup (Fin k) ℝ)
    (hC : (C : Matrix (Fin k) (Fin k) ℝ) = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks A.1 0 0 B.1))
    (x : ((hocolimShift ι F V).obj X).V.X n) (y : ((hocolimShift ι F V).obj Y).V.X m) :
    hocolimProduct ι S μ b h (((hocolimShift ι F V).obj X).V.act n A x)
      (((hocolimShift ι F V).obj Y).V.act m B y) =
        ((hocolimShift ι F V).obj Z).V.act k C (hocolimProduct ι S μ b h x y) :=
  spectrumHocolim.pairing_act (levelPairing ι S μ b h) A B C
    (fun _ _ x y => (μ.mul _).map_equivariant n m k h A B C hC x y) x y

theorem hocolimProduct_σ_right {p q l : ℕ} (h₁ : m + p = q) (h₂ : n + q = l) (h₄ : k + p = l)
    (x : ((hocolimShift ι F V).obj X).V.X n) (y : ((hocolimShift ι F V).obj Y).V.X m)
    (u : OnePoint (Fin p → ℝ)) :
    hocolimProduct ι S μ b h₂ x (((hocolimShift ι F V).obj Y).V.σ m p q h₁ y u) =
      ((hocolimShift ι F V).obj Z).V.σ k p l h₄ (hocolimProduct ι S μ b h x y) u :=
  spectrumHocolim.pairing_σ (levelPairing ι S μ b h) (levelPairing ι S μ b h₂) h₁ h₄ u
    (fun _ _ x y => (μ.mul _).map_σ_right n m p q k l h₁ h₂ h h₄ x y u) x y

theorem hocolimProduct_σ_left {p q l : ℕ} (h₁ : n + p = q) (h₂ : q + m = l) (h₄ : k + p = l)
    (C : Matrix.orthogonalGroup (Fin l) ℝ)
    (hC : ∀ (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ), (C : Matrix (Fin l) (Fin l) ℝ) *ᵥ
      (Fin.append (Fin.append a b ∘ Fin.cast h.symm) c ∘ Fin.cast h₄.symm) =
        Fin.append (Fin.append a c ∘ Fin.cast h₁.symm) b ∘ Fin.cast h₂.symm)
    (x : ((hocolimShift ι F V).obj X).V.X n) (y : ((hocolimShift ι F V).obj Y).V.X m)
    (u : OnePoint (Fin p → ℝ)) :
    hocolimProduct ι S μ b h₂ (((hocolimShift ι F V).obj X).V.σ n p q h₁ x u) y =
      ((hocolimShift ι F V).obj Z).V.act l C
        (((hocolimShift ι F V).obj Z).V.σ k p l h₄ (hocolimProduct ι S μ b h x y) u) :=
  spectrumHocolim.pairing_σ_left (levelPairing ι S μ b h) (levelPairing ι S μ b h₂) h₁ h₄ C u
    (fun _ _ x y => (μ.mul _).map_σ_left n m p q k l h₁ h₂ h h₄ C hC x y u) x y

/-- The group `K` acts on the products through both factors. -/
theorem hocolimProduct_ρ (g : K) (x : ((hocolimShift ι F V).obj X).V.X n)
    (y : ((hocolimShift ι F V).obj Y).V.X m) :
    (((hocolimShift ι F V).obj Z).ρ g).f k (hocolimProduct ι S μ b h x y) =
      hocolimProduct ι S μ b h ((((hocolimShift ι F V).obj X).ρ g).f n x)
        ((((hocolimShift ι F V).obj Y).ρ g).f m y) :=
  spectrumHocolim.pairing_map (levelPairing ι S μ b h) (levelPairing ι S μ b h) _ _ _
    (fun i j x y => μ.natural
      (fun _ _ _ h x y => embeddedProduct_ρ (S.embedding i j) b 1 g h x y) h x y) x y

/-- The products are natural in the spectra. -/
theorem hocolimProduct_hom {X' Y' Z' : GSpectrum.{u} G} {b' : GBimorphism X' Y' Z'} {f : X ⟶ X'}
    {g : Y ⟶ Y'} {e : Z ⟶ Z'} (he : ∀ n m k h x y, e.hom.f k (b.map n m k h x y) =
      b'.map n m k h (f.hom.f n x) (g.hom.f m y)) (x : ((hocolimShift ι F V).obj X).V.X n)
    (y : ((hocolimShift ι F V).obj Y).V.X m) :
    ((hocolimShift ι F V).map e).hom.f k (hocolimProduct ι S μ b h x y) =
      hocolimProduct ι S μ b' h (((hocolimShift ι F V).map f).hom.f n x)
        (((hocolimShift ι F V).map g).hom.f m y) :=
  spectrumHocolim.pairing_map (levelPairing ι S μ b h) (levelPairing ι S μ b' h) _ _ _
    (fun i j x y => μ.natural
      (fun _ _ _ h x y => embeddedProduct_hom h he (S.embedding i j).toIsometry x y) h x y) x y

end

end ComplementaryLemmas.GeometricProducts
