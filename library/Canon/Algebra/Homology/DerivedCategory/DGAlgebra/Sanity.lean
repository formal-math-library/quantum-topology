import Canon.Algebra.Homology.DerivedCategory.DGAlgebra

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

universe u

namespace DGAlgebra.Sanity

variable {k : Type u} [CommRing k] (A : CochainComplex (ModuleCat.{u} k) ℤ) [MonObj A]

/-- A map of dg-modules that is a quasi-isomorphism becomes invertible in `D(A)`.
Catalogue: rt-def-derived-category-dg-algebra-perfect-complexes. -/
theorem isIso_Q_map_of_quasiIso {M N : Mod _ A} (f : M ⟶ N) [QuasiIso f.hom] :
    IsIso ((Mod.weakEquivalences (HomologicalComplex.quasiIso _ _) A).Q.map f) :=
  MorphismProperty.Q_inverts _ f (inferInstanceAs (QuasiIso f.hom))

/-- The thick closure is invariant under quasi-isomorphism of dg-modules.
Catalogue: rt-def-derived-category-dg-algebra-perfect-complexes. -/
theorem thickClosure_of_quasiIso (S : ObjectProperty (Mod _ A)) {M N : Mod _ A} (f : M ⟶ N)
    [QuasiIso f.hom] (hN : Mod.thickClosure (HomologicalComplex.quasiIso _ _) A S N) :
    Mod.thickClosure (HomologicalComplex.quasiIso _ _) A S M := by
  intro P hS hext hret
  have := isIso_Q_map_of_quasiIso A f
  exact hret (Retract.ofIso
    (asIso ((Mod.weakEquivalences (HomologicalComplex.quasiIso _ _) A).Q.map f)))
    (hN P hS hext hret)

/-- The free module `A` is a perfect complex.
Catalogue: rt-def-derived-category-dg-algebra-perfect-complexes. -/
theorem perfect_regular :
    perfect k A
      ((Mod.weakEquivalences (HomologicalComplex.quasiIso _ _) A).Q.obj (Mod.regular A)) :=
  ⟨_, fun _ hS _ _ => hS _ rfl, ⟨Iso.refl _⟩⟩

/-- Perfect complexes are closed under retracts (direct summands) in `D(A)`.
Catalogue: rt-def-derived-category-dg-algebra-perfect-complexes. -/
theorem perfect_of_retract {X Y : DerivedCategory k A} (r : Retract X Y) (hY : perfect k A Y) :
    perfect k A X := by
  have := Localization.essSurj (Mod.weakEquivalences (HomologicalComplex.quasiIso _ _) A).Q
    (Mod.weakEquivalences (HomologicalComplex.quasiIso (ModuleCat.{u} k) (ComplexShape.up ℤ)) A)
  obtain ⟨M, hM, ⟨e⟩⟩ := hY
  let eX := (Mod.weakEquivalences (HomologicalComplex.quasiIso _ _) A).Q.objObjPreimageIso X
  refine ⟨_, fun P hS hext hret => ?_, ⟨eX⟩⟩
  exact hret (N := M) ⟨eX.hom ≫ r.i ≫ e.inv, e.hom ≫ r.r ≫ eX.inv, by simp⟩ (hM P hS hext hret)

/-- The degenerate case: a dg-module with zero underlying complex is perfect (from
`A ⟶ A ⟶ 0` by two-out-of-three), so `0 ∈ D_perf(A)`.
Catalogue: rt-def-derived-category-dg-algebra-perfect-complexes. -/
theorem perfect_of_isZero {M : Mod _ A} (hM : IsZero M.X) :
    perfect k A ((Mod.weakEquivalences (HomologicalComplex.quasiIso _ _) A).Q.obj M) := by
  refine ⟨M, fun P hS hext _ => ?_, ⟨Iso.refl _⟩⟩
  let g : Mod.regular A ⟶ M :=
    { hom := 0
      isModHom := ⟨hM.eq_of_tgt _ _⟩ }
  have hSE :
    (ShortComplex.mk (Mod.Hom.hom (𝟙 (Mod.regular A))) g.hom (hM.eq_of_tgt _ _)).ShortExact :=
    { exact := (ShortComplex.exact_iff_epi _ rfl).2 (inferInstanceAs (Epi (𝟙 A)))
      mono_f := inferInstanceAs (Mono (𝟙 A))
      epi_g := ⟨fun _ _ _ => hM.eq_of_src _ _⟩ }
  exact (hext (𝟙 (Mod.regular A)) g _ hSE).2.1 (hS _ rfl) (hS _ rfl)

variable {H : Type u} [Group H] (B : CochainComplex (Rep.{u} k H) ℤ) [MonObj B]

/-- A map of equivariant dg-modules that is a quasi-isomorphism becomes invertible in `D^H(B)`.
Catalogue: rt-def-derived-category-dg-algebra-perfect-complexes. -/
theorem isIso_equivariant_Q_map_of_quasiIso {M N : Mod _ B} (f : M ⟶ N) [QuasiIso f.hom] :
    IsIso ((Mod.weakEquivalences (HomologicalComplex.quasiIso _ _) B).Q.map f) :=
  MorphismProperty.Q_inverts _ f (inferInstanceAs (QuasiIso f.hom))

/-- For a representation `ρ` finitely generated and projective over `k`, the free equivariant
module `B ⊗ ρ` is an equivariant perfect complex.
Catalogue: rt-def-derived-category-dg-algebra-perfect-complexes. -/
theorem equivariantPerfect_free (ρ : Rep.{u} k H) [Module.Finite k ρ] [Module.Projective k ρ] :
    equivariantPerfect k H B ((Mod.weakEquivalences (HomologicalComplex.quasiIso _ _) B).Q.obj
      ((Mod.free B).obj ((HomologicalComplex.single _ _ 0).obj ρ))) :=
  ⟨_, fun _ hS _ _ => hS _ ⟨ρ, inferInstance, inferInstance, rfl⟩, ⟨Iso.refl _⟩⟩

end DGAlgebra.Sanity

namespace SimplicialObject.Sanity

variable {C : Type (u + 1)} [Category.{u} C] [HasCoproducts.{u} C] {Γ : Type u} [Group Γ]

/-- `Γ` acts diagonally on `P ⊗ EΓ`: `g` sends the summand `x ∈ Γⁿ⁺¹` to the summand `g x`, by the
action of `g` on `P`.
Catalogue: rt-con-explicit-model-derived-1-coinvariants. -/
theorem ι_tensorUniversalCover_map (P : SingleObj Γ ⥤ SimplicialObject C) (g : Γ) (n : ℕ)
    (x : Fin (n + 1) → Γ) :
    Sigma.ι (fun _ : Fin (n + 1) → Γ => (P.obj (SingleObj.star Γ)) _⦋n⦌) x ≫
      ((tensorUniversalCover Γ P).map (g : SingleObj.star Γ ⟶ SingleObj.star Γ)).app (op ⦋n⦌) =
    ((P.map (g : SingleObj.star Γ ⟶ SingleObj.star Γ)).app (op ⦋n⦌)) ≫
      Sigma.ι (fun _ : Fin (n + 1) → Γ => (P.obj (SingleObj.star Γ)) _⦋n⦌) (fun i => g * x i) := by
  simp [tensorUniversalCover, universalCover, Functor.uncurry, Action.functorCategoryEquivalence,
    Action.FunctorCategoryEquivalence.functor]
  erw [Sigma.ι_map_assoc, Sigma.ι_comp_map', Category.id_comp]
  rfl

variable [HasColimitsOfShape (SingleObj Γ) C]

/-- `∐_{x ∈ Γ} P₀ ⟶ P₀`, the action of `x⁻¹` on the summand `x`. -/
noncomputable abbrev levelZeroDesc (P : SingleObj Γ ⥤ SimplicialObject C) :
    (∐ fun _ : Fin (0 + 1) → Γ => (P.obj (SingleObj.star Γ)) _⦋0⦌) ⟶
      (P.obj (SingleObj.star Γ)) _⦋0⦌ :=
  Sigma.desc fun x => (P.map ((x 0)⁻¹ : SingleObj.star Γ ⟶ SingleObj.star Γ)).app (op ⦋0⦌)

/-- The cocone `levelZeroDesc` over level `0` of `P ⊗ EΓ`. -/
noncomputable def levelZeroCocone (P : SingleObj Γ ⥤ SimplicialObject C) :
    Cocone (tensorUniversalCover Γ P ⋙ (evaluation _ _).obj (op ⦋0⦌)) where
  pt := (P.obj (SingleObj.star Γ)) _⦋0⦌
  ι :=
    { app _ := levelZeroDesc P
      naturality := by
        intro X Y g
        obtain rfl : X = SingleObj.star Γ := rfl
        obtain rfl : Y = SingleObj.star Γ := rfl
        show ((tensorUniversalCover Γ P).map g).app (op ⦋0⦌) ≫ levelZeroDesc P =
          levelZeroDesc P ≫ 𝟙 _
        refine Sigma.hom_ext (f := fun _ : Fin (0 + 1) → Γ => (P.obj (SingleObj.star Γ)) _⦋0⦌)
          _ _ fun x => ?_
        calc _ = (Sigma.ι (fun _ : Fin (0 + 1) → Γ => (P.obj (SingleObj.star Γ)) _⦋0⦌) x ≫
              ((tensorUniversalCover Γ P).map g).app (op ⦋0⦌)) ≫ levelZeroDesc P :=
            (Category.assoc _ _ _).symm
          _ = ((P.map g).app (op ⦋0⦌) ≫ Sigma.ι (fun _ : Fin (0 + 1) → Γ =>
              (P.obj (SingleObj.star Γ)) _⦋0⦌) (fun i => g * x i)) ≫ levelZeroDesc P :=
            congrArg (· ≫ levelZeroDesc P) (ι_tensorUniversalCover_map P g 0 x)
          _ = (P.map ((x 0)⁻¹ : SingleObj.star Γ ⟶ SingleObj.star Γ)).app (op ⦋0⦌) := by
            rw [Category.assoc, levelZeroDesc, Sigma.ι_desc]
            refine (congrArg (fun f => NatTrans.app f (op ⦋0⦌)) (P.map_comp _ _)).symm.trans
              (congrArg (fun f => NatTrans.app (P.map f) (op ⦋0⦌)) ?_)
            show ((g : Γ) * x 0)⁻¹ * (g : Γ) = (x 0)⁻¹
            rw [mul_inv_rev, inv_mul_cancel_right]
          _ = _ := by rw [Category.comp_id, levelZeroDesc, Sigma.ι_desc] }

/-- The cocone `levelZeroCocone` is a colimit: `(∐_{x ∈ Γ} P₀)_Γ ≅ P₀`. -/
noncomputable def levelZeroIsColimit (P : SingleObj Γ ⥤ SimplicialObject C) :
    IsColimit (levelZeroCocone P) where
  desc s := Sigma.ι (fun _ : Fin (0 + 1) → Γ => (P.obj (SingleObj.star Γ)) _⦋0⦌) 1 ≫
    s.ι.app (SingleObj.star Γ)
  fac s j := by
    obtain rfl : j = SingleObj.star Γ := rfl
    show levelZeroDesc P ≫ Sigma.ι (fun _ : Fin (0 + 1) → Γ => (P.obj (SingleObj.star Γ)) _⦋0⦌) 1 ≫
      s.ι.app (SingleObj.star Γ) = s.ι.app (SingleObj.star Γ)
    refine Sigma.hom_ext _ _ fun x => ?_
    have h2 : ((tensorUniversalCover Γ P).map ((x 0)⁻¹ : SingleObj.star Γ ⟶ SingleObj.star Γ)).app
        (op ⦋0⦌) ≫ s.ι.app (SingleObj.star Γ) = s.ι.app (SingleObj.star Γ) := s.w _
    have h3 : (fun i => (x 0)⁻¹ * x i) = (1 : Fin (0 + 1) → Γ) := by
      funext i; fin_cases i; simp
    calc _ = (P.map ((x 0)⁻¹ : SingleObj.star Γ ⟶ SingleObj.star Γ)).app (op ⦋0⦌) ≫
          Sigma.ι (fun _ : Fin (0 + 1) → Γ => (P.obj (SingleObj.star Γ)) _⦋0⦌) 1 ≫
            s.ι.app (SingleObj.star Γ) := by rw [levelZeroDesc, Sigma.ι_desc_assoc]
      _ = (P.map ((x 0)⁻¹ : SingleObj.star Γ ⟶ SingleObj.star Γ)).app (op ⦋0⦌) ≫
          Sigma.ι (fun _ : Fin (0 + 1) → Γ => (P.obj (SingleObj.star Γ)) _⦋0⦌)
            (fun i => (x 0)⁻¹ * x i) ≫ s.ι.app (SingleObj.star Γ) := by rw [h3]
      _ = (Sigma.ι (fun _ : Fin (0 + 1) → Γ => (P.obj (SingleObj.star Γ)) _⦋0⦌) x ≫
          ((tensorUniversalCover Γ P).map ((x 0)⁻¹ : SingleObj.star Γ ⟶ SingleObj.star Γ)).app
            (op ⦋0⦌)) ≫ s.ι.app (SingleObj.star Γ) :=
          (Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ s.ι.app (SingleObj.star Γ))
              (ι_tensorUniversalCover_map P (x 0)⁻¹ 0 x)).symm
      _ = _ := (Category.assoc _ _ _).trans (congrArg (Sigma.ι _ x ≫ ·) h2)
  uniq s m hm := by
    rw [← hm (SingleObj.star Γ)]
    show m = Sigma.ι (fun _ : Fin (0 + 1) → Γ => (P.obj (SingleObj.star Γ)) _⦋0⦌) 1 ≫
      levelZeroDesc P ≫ m
    refine Eq.trans ?_ (Sigma.ι_desc_assoc (fun x : Fin (0 + 1) → Γ =>
      (P.map ((x 0)⁻¹ : SingleObj.star Γ ⟶ SingleObj.star Γ)).app (op ⦋0⦌)) 1 m).symm
    refine (Category.id_comp m).symm.trans (congrArg (· ≫ m) ?_)
    refine (NatTrans.id_app _ _).symm.trans ?_
    refine (congrArg (fun f => NatTrans.app f (op ⦋0⦌)) (P.map_id _)).symm.trans ?_
    exact congrArg (fun f => NatTrans.app (P.map f) (op ⦋0⦌))
      (by show (1 : Γ) = ((1 : Fin (0 + 1) → Γ) 0)⁻¹; simp)

/-- Level `0` of the model of the derived coinvariants is `P₀` itself: `(∐_{x ∈ Γ} P₀)_Γ ≅ P₀`,
whatever the action (the naive coinvariants would be `(P₀)_Γ`).
Catalogue: rt-con-explicit-model-derived-1-coinvariants. -/
theorem coinvariantsModel_zero (P : SingleObj Γ ⥤ SimplicialObject C) :
    Nonempty ((coinvariantsModel Γ P) _⦋0⦌ ≅ (P.obj (SingleObj.star Γ)) _⦋0⦌) :=
  ⟨colimitObjIsoColimitCompEvaluation _ _ ≪≫
    (colimit.isColimit _).coconePointUniqueUpToIso (levelZeroIsColimit P)⟩

end SimplicialObject.Sanity

namespace SimplicialObject.Sanity

variable (k : Type u) [CommRing k] (Γ : Type u) [Group Γ]

/-- The constant simplicial algebra `k[x]` with trivial `Γ`-action is its own free resolution.
Catalogue: rt-con-explicit-model-derived-1-coinvariants. -/
theorem freeResolution_const : Nonempty (FreeResolution k ((Functor.const (SingleObj Γ)).obj
    ((SimplicialObject.const _).obj (CommAlgCat.of k (MvPolynomial PUnit.{u + 1} k))))) :=
  ⟨{ P := _
     π := 𝟙 _
     quasiIso := by
       simp only [NatTrans.id_app, Functor.whiskerRight_id']
       infer_instance
     gen _ := PUnit
     equiv _ := AlgEquiv.refl
     σGen _ := id
     σ_equiv _ _ := rfl }⟩

variable {k Γ}

variable {O : SingleObj Γ ⥤ SimplicialObject (CommAlgCat.{u} k)}

/-- The degeneracies of a free resolution are the renamings along the generator maps: `σᵢ` sends
a polynomial `p` in the generators of `Pₙ` to `p` with each generator `x` replaced by `σGen i x`.
Catalogue: rt-con-explicit-model-derived-1-coinvariants. -/
theorem FreeResolution.σ_equiv_rename (R : FreeResolution k O) {n : ℕ} (i : Fin (n + 1))
    (p : MvPolynomial (R.gen n) k) :
    ((R.P.obj (SingleObj.star Γ)).σ i).hom (R.equiv n p) =
      R.equiv (n + 1) (MvPolynomial.rename (R.σGen i) p) := by
  have : ((R.P.obj (SingleObj.star Γ)).σ i).hom.comp (R.equiv n : _ →ₐ[k] _) =
      (R.equiv (n + 1) : _ →ₐ[k] _).comp (MvPolynomial.rename (R.σGen i)) :=
    MvPolynomial.algHom_ext fun x => by simpa using R.σ_equiv i x
  exact congrArg (fun f : MvPolynomial (R.gen n) k →ₐ[k] _ => f p) this

/-- Level `0` of the derived coinvariants of `O` is level `0` of the resolution `P`, not of `O`.
Catalogue: rt-con-explicit-model-derived-1-coinvariants. -/
theorem FreeResolution.derivedCoinvariants_zero (R : FreeResolution k O) :
    Nonempty (R.derivedCoinvariants _⦋0⦌ ≅ (R.P.obj (SingleObj.star Γ)) _⦋0⦌) := by
  have := hasColimitsOfSizeShrink.{u, 0, u, u} (CommAlgCat.{u} k)
  exact SimplicialObject.Sanity.coinvariantsModel_zero R.P

variable (k Γ) {X : Type u} (ρ : Γ →* End (CommAlgCat.of k (MvPolynomial X k)))

/-- `k[X̌] = k[X]` with a `Γ`-action `ρ` (e.g. induced by a linear action on `X̌`), as a
constant simplicial algebra, and its identity free resolution (it is already polynomial). -/
noncomputable def constPolyResolution :
    FreeResolution k (SingleObj.functor ρ ⋙ SimplicialObject.const _) where
  P := _
  π := 𝟙 _
  quasiIso := by
    simp only [NatTrans.id_app, Functor.whiskerRight_id']
    infer_instance
  gen _ := X
  equiv _ := AlgEquiv.refl
  σGen _ := id
  σ_equiv _ _ := rfl

/-- The source's model example, level `0`: for `Γ` acting on `k[X̌]` (`X` a basis of `X̌`), level
`0` of the derived coinvariants of the constant resolution is `Sym((k[Γ] ⊗ X̌)_Γ) = Sym(X̌) = k[X]`,
the polynomial algebra on the generators, whatever the action.
Catalogue: rt-con-explicit-model-derived-1-coinvariants. -/
theorem constPolyResolution_derivedCoinvariants_zero :
    Nonempty ((constPolyResolution k Γ ρ).derivedCoinvariants _⦋0⦌ ≅
      CommAlgCat.of k (MvPolynomial X k)) :=
  FreeResolution.derivedCoinvariants_zero _

/-- The model example at `S₂` swapping the coordinates of `X̌ = ℚ²`: level `0` of the derived
coinvariants of `ℚ[x₁, x₂]` is `ℚ[x₁, x₂]` (the naive coinvariants would be `ℚ[x₁, x₂]_{S₂}`).
Catalogue: rt-con-explicit-model-derived-1-coinvariants. -/
theorem planeResolution_derivedCoinvariants_zero
    (ρ : Equiv.Perm (Fin 2) →* End (CommAlgCat.of ℚ (MvPolynomial (Fin 2) ℚ))) :
    Nonempty ((constPolyResolution ℚ (Equiv.Perm (Fin 2)) ρ).derivedCoinvariants _⦋0⦌ ≅
      CommAlgCat.of ℚ (MvPolynomial (Fin 2) ℚ)) :=
  constPolyResolution_derivedCoinvariants_zero ℚ _ ρ

end SimplicialObject.Sanity

