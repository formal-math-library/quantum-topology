import Canon.AlgebraicTopology.Spectrum.LSpectrum.HomotopyLimit

universe w u v

open CategoryTheory Limits Opposite Simplicial

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}
  {𝒟 : Type w} [SmallCategory 𝒟] [HasProducts.{w} (Spectrum.{u, v} A)]
  [HasLimitsOfSize.{0, 0} (Spectrum.{u, v} A)]

set_option hygiene false in
local notation "Δtop" => ObjectProperty.lift (fun K : TopCat.{v} => LocallyCompactSpace K)
  SimplexCategory.toTop.{v}
  fun n => inferInstanceAs (LocallyCompactSpace (ULift (stdSimplex ℝ (Fin (n.len + 1)))))

/-- In `holim E` the vertex `δ⁰` of the path over `f : f₀ → f₁` (a `1`-simplex of `N𝒟ᵒᵖ`, factor
`E(f₁)` of `C¹`) is the degree-`0` coordinate at `f₁`.
Catalogue: ht-def-homotopy-limit-3. -/
theorem Spectrum.holim_vertex_zero (E : 𝒟ᵒᵖ ⥤ Spectrum.{u, v} A) (f : ComposableArrows 𝒟ᵒᵖ 1) :
    (end_.π _ ⦋1⦌ : Spectrum.holim E ⟶ _) ≫
        ((Spectrum.cotensorFunctor A).map ((Δtop).map (SimplexCategory.δ 0)).op).app _ ≫
        ((Spectrum.cotensorFunctor A).obj (op ((Δtop).obj ⦋0⦌))).map
          (Pi.π (fun x : ComposableArrows 𝒟ᵒᵖ 1 ↦ E.obj (x.obj (Fin.last 1))) f) =
      (end_.π _ ⦋0⦌ : Spectrum.holim E ⟶ _) ≫
        ((Spectrum.cotensorFunctor A).obj (op ((Δtop).obj ⦋0⦌))).map
          (Pi.π (fun x : ComposableArrows 𝒟ᵒᵖ 0 ↦ E.obj (x.obj (Fin.last 0)))
            ((nerve 𝒟ᵒᵖ).δ (n := 0) 0 f)) := by
  have h := end_.condition (functorCotensorProductDiagram (Spectrum.cotensorFunctor A) Δtop
    E.cobarConstruction) (SimplexCategory.δ (0 : Fin 2))
  have hc : E.cobarConstruction.δ (n := 0) 0 ≫
      Pi.π (fun x : ComposableArrows 𝒟ᵒᵖ 1 ↦ E.obj (x.obj (Fin.last 1))) f =
        Pi.π (fun x : ComposableArrows 𝒟ᵒᵖ 0 ↦ E.obj (x.obj (Fin.last 0)))
          ((nerve 𝒟ᵒᵖ).δ (n := 0) 0 f) :=
    (Pi.lift_π _ _).trans ((congrArg
        (Pi.π (fun x : ComposableArrows 𝒟ᵒᵖ 0 ↦ E.obj (x.obj (Fin.last 0)))
          ((nerve 𝒟ᵒᵖ).δ (n := 0) 0 f) ≫ ·)
      ((Category.id_comp _).trans ((congrArg E.map (f.map_id 1)).trans (E.map_id _)))).trans
      (Category.comp_id _))
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) h.symm).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (((Spectrum.cotensorFunctor A).obj (op ((Δtop).obj ⦋0⦌))).map_comp _ _).symm.trans
    (congrArg ((Spectrum.cotensorFunctor A).obj (op ((Δtop).obj ⦋0⦌))).map hc)

/-- In `holim E` the vertex `δ¹` of the path over `f : f₀ → f₁` (a `1`-simplex of `N𝒟ᵒᵖ`, factor
`E(f₁)` of `C¹`) is `E(f)` applied to the degree-`0` coordinate at `f₀`.
Catalogue: ht-def-homotopy-limit-3. -/
theorem Spectrum.holim_vertex_one (E : 𝒟ᵒᵖ ⥤ Spectrum.{u, v} A) (f : ComposableArrows 𝒟ᵒᵖ 1) :
    (end_.π _ ⦋1⦌ : Spectrum.holim E ⟶ _) ≫
        ((Spectrum.cotensorFunctor A).map ((Δtop).map (SimplexCategory.δ 1)).op).app _ ≫
        ((Spectrum.cotensorFunctor A).obj (op ((Δtop).obj ⦋0⦌))).map
          (Pi.π (fun x : ComposableArrows 𝒟ᵒᵖ 1 ↦ E.obj (x.obj (Fin.last 1))) f) =
      (end_.π _ ⦋0⦌ : Spectrum.holim E ⟶ _) ≫
        ((Spectrum.cotensorFunctor A).obj (op ((Δtop).obj ⦋0⦌))).map
          (Pi.π (fun x : ComposableArrows 𝒟ᵒᵖ 0 ↦ E.obj (x.obj (Fin.last 0)))
            ((nerve 𝒟ᵒᵖ).δ (n := 0) 1 f) ≫ E.map f.hom) := by
  have h := end_.condition (functorCotensorProductDiagram (Spectrum.cotensorFunctor A) Δtop
    E.cobarConstruction) (SimplexCategory.δ (1 : Fin 2))
  have hc : E.cobarConstruction.δ (n := 0) 1 ≫
      Pi.π (fun x : ComposableArrows 𝒟ᵒᵖ 1 ↦ E.obj (x.obj (Fin.last 1))) f =
        Pi.π (fun x : ComposableArrows 𝒟ᵒᵖ 0 ↦ E.obj (x.obj (Fin.last 0)))
          ((nerve 𝒟ᵒᵖ).δ (n := 0) 1 f) ≫ E.map f.hom :=
    (Pi.lift_π _ _).trans (congrArg (Pi.π _ _ ≫ ·) (Category.id_comp (E.map f.hom)))
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) h.symm).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  exact (((Spectrum.cotensorFunctor A).obj (op ((Δtop).obj ⦋0⦌))).map_comp _ _).symm.trans
    (congrArg ((Spectrum.cotensorFunctor A).obj (op ((Δtop).obj ⦋0⦌))).map hc)

/-- The homotopy limit of the empty diagram is terminal: every `C^q(E, 𝒟, ∗)` is an empty
product, a terminal spectrum (its levels are points), so every `F(Δ^q₊, C^q)` and the end are.
Catalogue: ht-def-homotopy-limit-3. -/
theorem Spectrum.holim_isTerminal_of_isEmpty [IsEmpty 𝒟] (E : 𝒟ᵒᵖ ⥤ Spectrum.{u, v} A) :
    Nonempty (IsTerminal (Spectrum.holim E)) := by
  have hpt : ∀ (X : Spectrum.{u, v} A), IsTerminal X → ∀ V x, x = X.obj.base V := fun X hX V x =>
    congrArg (fun f : X ⟶ X => f.hom.map V x)
      (hX.hom_ext (𝟙 X) (ObjectProperty.homMk (Prespectrum.constHom X.obj X.obj)))
  have hK : ∀ n, IsTerminal (E.cobarConstruction.obj n) := fun n =>
    have : IsEmpty (ComposableArrows 𝒟ᵒᵖ n.len) := ⟨fun d => isEmptyElim (d.obj 0).unop⟩
    IsTerminal.ofUniqueHom (fun _ => Pi.lift fun d => isEmptyElim d)
      (fun _ _ => Pi.hom_ext _ _ fun d => isEmptyElim d)
  have hcot : ∀ (K : (ObjectProperty.FullSubcategory fun K : TopCat.{v} =>
      LocallyCompactSpace K)ᵒᵖ) (X : Spectrum.{u, v} A), IsTerminal X →
      ∀ (Y : Spectrum.{u, v} A) (φ ψ : Y ⟶ ((Spectrum.cotensorFunctor A).obj K).obj X), φ = ψ :=
    fun K X hX Y φ ψ => ObjectProperty.hom_ext _ (Prespectrum.Hom.ext (funext fun V =>
      ContinuousMap.ext fun y => ContinuousMap.ext fun t =>
        (hpt X hX V _).trans (hpt X hX V _).symm))
  exact ⟨IsTerminal.ofUniqueHom
    (fun Y => end_.lift (fun j => ObjectProperty.homMk (Prespectrum.constHom Y.obj _))
      fun i j _ => hcot (op ((Δtop).obj i)) (E.cobarConstruction.obj j) (hK j) Y _ _)
    (fun Y _ => end_.hom_ext fun j =>
      hcot (op ((Δtop).obj j)) (E.cobarConstruction.obj j) (hK j) Y _ _)⟩

end CoordinateFree
