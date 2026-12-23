import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.GammaMapping
import Canon.Lemmas.CobordismProgram.SpectrumMaps.Strictification

/-!
# Maps out of the spectrum of a Γ-space

For a Γ-space `A` and a spectrum `K` the families of coherent maps from the spectrum of `A` to `K`
are the maps of Γ-spaces from the product of `A` with the parameters to the Γ-space of maps into
`K`.

## Main definitions

* `CobordismProgram.gammaAdjunctionEquiv A K L`: the bijection.

## Main statements

* `CobordismProgram.ofMapping_precomp`, `CobordismProgram.ofMapping_postcomp`,
  `CobordismProgram.ofMapping_source`: it is natural in the three variables.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace CobordismProgram

open CoherentSpectrumMap

variable {A B : SegalGamma ⥤ SSet.{0}} {K K' : SSet.Spectrum.{0}} {L L' : SSet.{0}}

/-- The simplex of the reduced Γ-space of a simplex of the Γ-space. -/
abbrev levelSimplex (m : ℕ) (k : SimplexCategoryᵒᵖ) (x : (A.obj ((sphereIndex m).obj k)).obj k) :
    (deloopingLevel A m).obj k :=
  Quot.mk _ (some x)

/-- The identity of the index set of a level, in the maps out of it. -/
abbrev genericSimplexAt (m : ℕ) (k : SimplexCategoryᵒᵖ) :
    (deloopingLevel (representableGamma ((sphereIndex m).obj k)) m).obj k :=
  levelSimplex (A := representableGamma ((sphereIndex m).obj k)) m k (𝟙 _)

/-- Composition of the maps of a Γ-space, on simplices. -/
theorem gamma_map_comp_apply (A : SegalGamma ⥤ SSet.{0}) {r s t : SegalGamma} (f : r ⟶ s)
    (g : s ⟶ t) (k : SimplexCategoryᵒᵖ) (x : (A.obj r).obj k) :
    (A.map (f ≫ g)).app k x = (A.map g).app k ((A.map f).app k x) := by
  rw [A.map_comp]
  rfl

/-- The structure map of the spectrum of a Γ-space on a simplex of the Γ-space. -/
theorem σ_levelSimplex (m : ℕ) {k : SimplexCategoryᵒᵖ}
    (x : (A.obj ((sphereIndex m).obj k)).obj k) (e : (Δ[1] : SSet.{0}).obj k) :
    ((deloopingSpectrumSSet A).σ m).app k (levelSimplex m k x, e) =
      levelSimplex (m + 1) k ((A.map (sliceMap m e)).app k x) := by
  refine congrArg (fun y => Quot.mk _ (some y)) ?_
  change (A.obj _).map (𝟙 k) ((A.map (sliceMap m e)).app k x) = _
  rw [(A.obj _).map_id]
  rfl

/-- The restriction of a level of the spectrum of a Γ-space on a simplex of the Γ-space. -/
theorem map_levelSimplex (m : ℕ) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (x : (A.obj ((sphereIndex m).obj k)).obj k) :
    (deloopingLevel A m).map θ (levelSimplex m k x) =
      levelSimplex m l ((A.map ((sphereIndex m).map θ)).app l ((A.obj _).map θ x)) := by
  refine congrArg (fun y => Quot.mk _ (some y)) ?_
  exact (NatTrans.naturality_apply (A.map ((sphereIndex m).map θ)) θ x).symm

/-- The maps out of `⟨r⟩` applied to a simplex of `A⟨r⟩`, on the reduced values. -/
def pairValue {r : SegalGamma} (m : ℕ) (k : SimplexCategoryᵒᵖ) (x : (A.obj r).obj k) :
    (deloopingLevel (representableGamma r) m).obj k → (deloopingLevel A m).obj k :=
  Quot.map (Option.map fun f : r ⟶ (sphereIndex m).obj k => (A.map f).app k x) (by
    rintro _ _ ⟨rfl, g, rfl⟩
    exact ⟨rfl, (A.map (show r ⟶ ((0 : ℕ) : SegalGamma) from g)).app k x,
      congrArg some (gamma_map_comp_apply A _ (fromZero _) k x)⟩)

/-- The maps out of `⟨r⟩` applied to a family of simplices of `A⟨r⟩`, on a level. -/
def pairMap {r : SegalGamma} (m : ℕ) (a : L ⟶ A.obj r) :
    deloopingLevel (representableGamma r) m ⊗ L ⟶ deloopingLevel A m where
  app k := ↾fun p => pairValue m k (a.app k p.2) p.1
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨y, t⟩ => ?_
    obtain ⟨_ | f⟩ := y
    · rfl
    · change levelSimplex (A := A) m l
          ((A.map (f ≫ (sphereIndex m).map θ)).app l (a.app l (L.map θ t))) =
        (deloopingLevel A m).map θ (levelSimplex m k ((A.map f).app k (a.app k t)))
      rw [map_levelSimplex, gamma_map_comp_apply, NatTrans.naturality_apply a θ t,
        NatTrans.naturality_apply (A.map f) θ]
      rfl

/-- The coherent maps out of the maps out of `⟨r⟩` given by a family of simplices of `A⟨r⟩` and
a family of coherent maps out of the spectrum of `A`. -/
noncomputable def pairFamily {r : SegalGamma} (a : L ⟶ A.obj r)
    (c : CoherentSpectrumMap (deloopingSpectrumSSet A) K L) :
    CoherentSpectrumMap (representableSpectrum r) K L :=
  sourceAlong (A := representableSpectrum r) (B := deloopingSpectrumSSet A) (fun m => pairMap m a)
    (fun _ _ _ => rfl)
    (fun m k y t e => by
      obtain ⟨_ | f⟩ := y
      · exact (σ_base_apply (deloopingSpectrumSSet A) m k e).symm
      · refine (congrArg (pairValue (A := A) (m + 1) k (a.app k t))
          (σ_levelSimplex (A := representableGamma r) m f e)).trans ?_
        refine Eq.trans ?_ (σ_levelSimplex (A := A) m ((A.map f).app k (a.app k t)) e).symm
        exact congrArg (levelSimplex (m + 1) k) (gamma_map_comp_apply A f (sliceMap m e) k _)) c

/-- **The map of Γ-spaces of a family of coherent maps** out of the spectrum of a Γ-space. -/
noncomputable def toMapping (c : CoherentSpectrumMap (deloopingSpectrumSSet A) K L) :
    A ⊗ (Functor.const SegalGamma).obj L ⟶ mappingGamma.obj K where
  app r :=
    { app := fun j => ↾fun p : (A.obj r).obj j × L.obj j =>
        (pairFamily (SSet.yonedaEquiv.symm p.1) (c.precomp (SSet.yonedaEquiv.symm p.2)) :
          ((mappingGamma.obj K).obj r).obj j)
      naturality := fun j l θ => by
        refine ConcreteCategory.hom_ext _ _ fun ⟨x, κ⟩ => ?_
        have hx : (SSet.yonedaEquiv (n := l.unop)).symm ((A.obj r).map θ x) =
            SSet.stdSimplex.map θ.unop ≫ (SSet.yonedaEquiv (n := j.unop)).symm x :=
          (SSet.yonedaEquiv_symm_naturality_left θ.unop x).symm
        have hκ : (SSet.yonedaEquiv (n := l.unop)).symm (L.map θ κ) =
            SSet.stdSimplex.map θ.unop ≫ (SSet.yonedaEquiv (n := j.unop)).symm κ :=
          (SSet.yonedaEquiv_symm_naturality_left θ.unop κ).symm
        change pairFamily ((SSet.yonedaEquiv (n := l.unop)).symm ((A.obj r).map θ x))
            (c.precomp ((SSet.yonedaEquiv (n := l.unop)).symm (L.map θ κ))) =
          (pairFamily ((SSet.yonedaEquiv (n := j.unop)).symm x)
            (c.precomp ((SSet.yonedaEquiv (n := j.unop)).symm κ))).precomp
              (SSet.stdSimplex.map θ.unop)
        rw [hx, hκ]
        exact ext_apply (fun _ _ _ _ => rfl) fun _ _ _ _ _ _ => rfl }
  naturality r s g := by
    refine SSet.hom_ext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, κ⟩ => ?_
    change pairFamily ((SSet.yonedaEquiv (n := j.unop)).symm ((A.map g).app j x))
        (c.precomp (SSet.yonedaEquiv.symm κ)) =
      source (representableSpectrumMap g) (pairFamily ((SSet.yonedaEquiv (n := j.unop)).symm x)
        (c.precomp (SSet.yonedaEquiv.symm κ)))
    rw [← SSet.yonedaEquiv_symm_comp x (A.map g)]
    have key : ∀ m k (y : (deloopingLevel (representableGamma s) m).obj k) t,
        pairValue (A := A) m k ((A.map g).app k
          (((SSet.yonedaEquiv (n := j.unop)).symm x).app k t)) y =
        pairValue m k (((SSet.yonedaEquiv (n := j.unop)).symm x).app k t)
          (((representableSpectrumMap g).app m).app k y) := fun m k y t => by
      obtain ⟨_ | f⟩ := y
      · rfl
      · exact congrArg (levelSimplex m k) (gamma_map_comp_apply A g f k _).symm
    refine ext_apply (fun m k y t => ?_) fun m k y t e h => ?_
    · exact congrArg (fun z => (c.app m).app k (z, _)) (key m k y t)
    · exact congrArg (fun z => (c.homotopy m).app k (((z, _), e), h)) (key m k y t)

/-- The member of a map of Γ-spaces at a simplex. -/
abbrev mappingMember (ψ : A ⊗ (Functor.const SegalGamma).obj L ⟶ mappingGamma.obj K)
    {r : SegalGamma} {k : SimplexCategoryᵒᵖ} (x : (A.obj r).obj k) (κ : L.obj k) :
    CoherentSpectrumMap (representableSpectrum r) K (SSet.stdSimplex.obj k.unop) :=
  (ψ.app r).app k (x, κ)

/-- The members are natural in the simplex. -/
theorem mappingMember_map (ψ : A ⊗ (Functor.const SegalGamma).obj L ⟶ mappingGamma.obj K)
    {r : SegalGamma} {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) (x : (A.obj r).obj k) (κ : L.obj k) :
    mappingMember ψ ((A.obj r).map θ x) (L.map θ κ) =
      (mappingMember ψ x κ).precomp (SSet.stdSimplex.map θ.unop) :=
  NatTrans.naturality_apply (ψ.app r) θ ((x, κ) : (A.obj r ⊗ L).obj k)

/-- The members are natural in the finite set. -/
theorem mappingMember_source (ψ : A ⊗ (Functor.const SegalGamma).obj L ⟶ mappingGamma.obj K)
    {r s : SegalGamma} (g : r ⟶ s) {k : SimplexCategoryᵒᵖ} (x : (A.obj r).obj k) (κ : L.obj k) :
    mappingMember ψ ((A.map g).app k x) κ =
      source (representableSpectrumMap g) (mappingMember ψ x κ) :=
  congrArg (fun α => α.app k ((x, κ) : (A.obj r ⊗ L).obj k)) (ψ.naturality g)

section Inverse

variable (ψ : A ⊗ (Functor.const SegalGamma).obj L ⟶ mappingGamma.obj K)

/-- The value of a map of Γ-spaces at a simplex of a level. -/
noncomputable def levelValue (m : ℕ) {k : SimplexCategoryᵒᵖ} (κ : L.obj k) :
    (deloopingLevel A m).obj k → (K.X m).obj k :=
  Quot.lift (fun a => a.elim (baseAt K m k) fun x =>
      ((mappingMember ψ x κ).app m).app k (genericSimplexAt m k, genericSimplex k)) (by
    rintro _ _ ⟨rfl, x, rfl⟩
    change ((mappingMember ψ ((A.map (fromZero _)).app k x) κ).app m).app k _ = baseAt K m k
    rw [mappingMember_source]
    refine (congrArg (fun y => ((mappingMember ψ x κ).app m).app k (y, genericSimplex k)) ?_).trans
      (app_base_apply (mappingMember ψ x κ) m k _)
    exact Quot.sound ⟨rfl, CategoryStruct.id (obj := SegalGamma) (0 : ℕ),
      congrArg some ((Category.comp_id (fromZero ((sphereIndex m).obj k))).trans
        (Category.id_comp (fromZero ((sphereIndex m).obj k))).symm)⟩)

/-- The value of a map of Γ-spaces at the homotopy of a simplex of a level. -/
noncomputable def levelHomotopy (m : ℕ) {k : SimplexCategoryᵒᵖ} (κ : L.obj k)
    (e h : (Δ[1] : SSet.{0}).obj k) : (deloopingLevel A m).obj k → (K.X (m + 1)).obj k :=
  Quot.lift (fun a => a.elim (baseAt K (m + 1) k) fun x =>
      ((mappingMember ψ x κ).homotopy m).app k (((genericSimplexAt m k, genericSimplex k), e), h))
          (by
    rintro _ _ ⟨rfl, x, rfl⟩
    change ((mappingMember ψ ((A.map (fromZero _)).app k x) κ).homotopy m).app k _ =
      baseAt K (m + 1) k
    rw [mappingMember_source]
    refine (congrArg (fun y =>
        ((mappingMember ψ x κ).homotopy m).app k (((y, genericSimplex k), e), h)) ?_).trans
      (homotopy_base_apply (mappingMember ψ x κ) m k _ e h)
    exact Quot.sound ⟨rfl, CategoryStruct.id (obj := SegalGamma) (0 : ℕ),
      congrArg some ((Category.comp_id (fromZero ((sphereIndex m).obj k))).trans
        (Category.id_comp (fromZero ((sphereIndex m).obj k))).symm)⟩)

/-- The member at a restricted simplex, evaluated at the generic simplex, is the member at the
simplex evaluated at the restricted generic simplex. -/
theorem genericSimplexAt_map (m : ℕ) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) :
    ((representableSpectrumMap ((sphereIndex m).map θ)).app m).app l (genericSimplexAt m l) =
      (deloopingLevel (representableGamma ((sphereIndex m).obj k)) m).map θ
        (genericSimplexAt m k) :=
  congrArg (fun y => Quot.mk _ (some y))
    ((Category.comp_id ((sphereIndex m).map θ)).trans
      (Category.id_comp ((sphereIndex m).map θ)).symm)

/-- The restricted identity simplex of the parameters. -/
theorem idSimplex_map {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) :
    (SSet.stdSimplex.map θ.unop).app l (genericSimplex l) =
      (SSet.stdSimplex.obj k.unop : SSet.{0}).map θ (genericSimplex k) :=
  congrArg SSet.stdSimplex.objEquiv.symm
    ((Category.id_comp θ.unop).trans (Category.comp_id θ.unop).symm)

/-- **The family of coherent maps of a map of Γ-spaces.** -/
noncomputable def ofMapping : CoherentSpectrumMap (deloopingSpectrumSSet A) K L :=
  ofApply
    (fun m =>
      { app := fun k => ↾fun p : (deloopingLevel A m).obj k × L.obj k => levelValue ψ m p.2 p.1
        naturality := fun k l θ => by
          refine ConcreteCategory.hom_ext _ _ fun ⟨y, κ⟩ => ?_
          obtain ⟨_ | x⟩ := y
          · exact NatTrans.naturality_apply (K.base m) θ PUnit.unit
          · change levelValue ψ m (L.map θ κ) ((deloopingLevel A m).map θ (levelSimplex m k x)) =
              (K.X m).map θ (((mappingMember ψ x κ).app m).app k
                (genericSimplexAt m k, genericSimplex k))
            rw [map_levelSimplex]
            change ((mappingMember ψ ((A.map ((sphereIndex m).map θ)).app l
              ((A.obj _).map θ x)) (L.map θ κ)).app m).app l _ = _
            rw [mappingMember_source, mappingMember_map]
            change ((mappingMember ψ x κ).app m).app l
              (((representableSpectrumMap ((sphereIndex m).map θ)).app m).app l
                  (genericSimplexAt m l), (SSet.stdSimplex.map θ.unop).app l (genericSimplex l)) = _
            rw [genericSimplexAt_map, idSimplex_map]
            exact NatTrans.naturality_apply ((mappingMember ψ x κ).app m) θ
              ((genericSimplexAt m k, genericSimplex k) :
                (deloopingLevel (representableGamma ((sphereIndex m).obj k)) m ⊗
                  SSet.stdSimplex.obj k.unop).obj k) })
    (fun m =>
      { app := fun k => ↾fun p : (((deloopingLevel A m).obj k × L.obj k) ×
            (Δ[1] : SSet.{0}).obj k) × (Δ[1] : SSet.{0}).obj k =>
          levelHomotopy ψ m p.1.1.2 p.1.2 p.2 p.1.1.1
        naturality := fun k l θ => by
          refine ConcreteCategory.hom_ext _ _ fun ⟨⟨⟨y, κ⟩, e⟩, h⟩ => ?_
          obtain ⟨_ | x⟩ := y
          · exact NatTrans.naturality_apply (K.base (m + 1)) θ PUnit.unit
          · change levelHomotopy ψ m (L.map θ κ) ((Δ[1] : SSet.{0}).map θ e)
                ((Δ[1] : SSet.{0}).map θ h) ((deloopingLevel A m).map θ (levelSimplex m k x)) =
              (K.X (m + 1)).map θ (((mappingMember ψ x κ).homotopy m).app k
                (((genericSimplexAt m k, genericSimplex k), e), h))
            rw [map_levelSimplex]
            change ((mappingMember ψ ((A.map ((sphereIndex m).map θ)).app l
              ((A.obj _).map θ x)) (L.map θ κ)).homotopy m).app l _ = _
            rw [mappingMember_source, mappingMember_map]
            change ((mappingMember ψ x κ).homotopy m).app l
              (((((representableSpectrumMap ((sphereIndex m).map θ)).app m).app l
                  (genericSimplexAt m l), (SSet.stdSimplex.map θ.unop).app l (genericSimplex l)),
                (Δ[1] : SSet.{0}).map θ e), (Δ[1] : SSet.{0}).map θ h) = _
            rw [genericSimplexAt_map, idSimplex_map]
            exact NatTrans.naturality_apply ((mappingMember ψ x κ).homotopy m) θ
              ((((genericSimplexAt m k, genericSimplex k), e), h) :
                (((deloopingLevel (representableGamma ((sphereIndex m).obj k)) m ⊗
                  SSet.stdSimplex.obj k.unop) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{0}).obj k) })
    (fun _ _ _ => rfl)
    (fun m k y κ e => by
      obtain ⟨_ | x⟩ := y
      · exact (congrArg (levelValue ψ (m + 1) κ)
          (σ_base_apply (deloopingSpectrumSSet A) m k e)).symm
      · refine Eq.trans ?_ (congrArg (levelValue ψ (m + 1) κ)
          (σ_levelSimplex (A := A) m x e)).symm
        change ((mappingMember ψ x κ).homotopy m).app k _ =
          ((mappingMember ψ ((A.map (sliceMap m e)).app k x) κ).app (m + 1)).app k _
        rw [mappingMember_source]
        refine (homotopy_zero_apply (mappingMember ψ x κ) m k _ _ e).trans ?_
        refine congrArg (fun z => ((mappingMember ψ x κ).app (m + 1)).app k (z, genericSimplex k))
            ?_
        refine (σ_levelSimplex (A := representableGamma ((sphereIndex m).obj k)) m (𝟙 _) e).trans ?_
        exact congrArg (fun y => Quot.mk _ (some y))
          ((Category.id_comp (sliceMap m e)).trans (Category.comp_id (sliceMap m e)).symm))
    (fun m k y κ e => by
      obtain ⟨_ | x⟩ := y
      · exact (σ_base_apply K m k e).symm
      · exact homotopy_one_apply (mappingMember ψ x κ) m k _ _ e)
    (fun _ _ _ _ _ => rfl)
    fun m k y κ e h he => by
      obtain ⟨_ | x⟩ := y
      · rfl
      · exact homotopy_boundary_apply (mappingMember ψ x κ) m k _ _ he h

/-- The map of the family of a map is the map. -/
theorem toMapping_ofMapping : toMapping (ofMapping ψ) = ψ := by
  refine NatTrans.ext (funext fun r => SSet.hom_ext fun j =>
    ConcreteCategory.hom_ext _ _ fun ⟨x, κ⟩ => ?_)
  refine ext_apply (g := mappingMember ψ x κ) (fun m k y t => ?_) fun m k y t e h => ?_
  · obtain ⟨s, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
    obtain ⟨_ | f⟩ := y
    · exact (app_base_apply (mappingMember ψ x κ) m k _).symm
    · change ((mappingMember ψ ((A.map f).app k ((A.obj r).map s.op x))
        (L.map s.op κ)).app m).app k _ = _
      rw [mappingMember_source, mappingMember_map]
      exact congrArg (((mappingMember ψ x κ).app m).app k)
        (Prod.ext (congrArg (fun y => Quot.mk _ (some y)) (Category.comp_id f))
          (congrArg SSet.stdSimplex.objEquiv.symm (Category.id_comp s)))
  · obtain ⟨s, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
    obtain ⟨_ | f⟩ := y
    · exact (homotopy_base_apply (mappingMember ψ x κ) m k _ e h).symm
    · change ((mappingMember ψ ((A.map f).app k ((A.obj r).map s.op x))
        (L.map s.op κ)).homotopy m).app k _ = _
      rw [mappingMember_source, mappingMember_map]
      exact congrArg (fun z => ((mappingMember ψ x κ).homotopy m).app k ((z, e), h))
        (Prod.ext (congrArg (fun y => Quot.mk _ (some y)) (Category.comp_id f))
          (congrArg SSet.stdSimplex.objEquiv.symm (Category.id_comp s)))

end Inverse

/-- The family of the map of a family is the family. -/
theorem ofMapping_toMapping (c : CoherentSpectrumMap (deloopingSpectrumSSet A) K L) :
    ofMapping (toMapping c) = c := by
  have key : ∀ m k (x : (A.obj ((sphereIndex m).obj k)).obj k),
      pairValue (A := A) m k
        (((SSet.yonedaEquiv (n := k.unop)).symm x).app k (genericSimplex k)) (genericSimplexAt m k)
            =
        levelSimplex m k x := fun m k x => by
    change levelSimplex m k ((A.map (𝟙 ((sphereIndex m).obj k))).app k
      (((SSet.yonedaEquiv (n := k.unop)).symm x).app k (genericSimplex k))) = _
    rw [A.map_id]
    exact congrArg (levelSimplex m k) (SSet.yonedaEquiv.apply_symm_apply x)
  refine ext_apply (fun m k y κ => ?_) fun m k y κ e h => ?_
  · obtain ⟨_ | x⟩ := y
    · exact (app_base_apply c m k κ).symm
    · exact congrArg ((c.app m).app k)
        (Prod.ext (key m k x) (SSet.yonedaEquiv.apply_symm_apply κ))
  · obtain ⟨_ | x⟩ := y
    · exact (homotopy_base_apply c m k κ e h).symm
    · exact congrArg (fun z => (c.homotopy m).app k ((z, e), h))
        (Prod.ext (key m k x) (SSet.yonedaEquiv.apply_symm_apply κ))

/-- **Maps of Γ-spaces into the Γ-space of maps to a spectrum are the families of coherent maps
out of the spectrum of the Γ-space.** -/
noncomputable def gammaAdjunctionEquiv (A : SegalGamma ⥤ SSet.{0}) (K : SSet.Spectrum.{0})
    (L : SSet.{0}) :
    (A ⊗ (Functor.const SegalGamma).obj L ⟶ mappingGamma.obj K) ≃
      CoherentSpectrumMap (deloopingSpectrumSSet A) K L :=
  ⟨ofMapping, toMapping, toMapping_ofMapping, ofMapping_toMapping⟩

/-- The bijection is natural in the parameters. -/
theorem ofMapping_precomp (ψ : A ⊗ (Functor.const SegalGamma).obj L ⟶ mappingGamma.obj K)
    (g : L' ⟶ L) :
    ofMapping ((A ◁ (Functor.const SegalGamma).map g) ≫ ψ) = (ofMapping ψ).precomp g := by
  refine ext_apply (fun m k y κ => ?_) fun m k y κ e h => ?_ <;> obtain ⟨_ | x⟩ := y <;> rfl

/-- The bijection is natural in the target. -/
theorem ofMapping_postcomp (ψ : A ⊗ (Functor.const SegalGamma).obj L ⟶ mappingGamma.obj K)
    (g : K ⟶ K') :
    ofMapping (ψ ≫ mappingGamma.map g) = (ofMapping ψ).postcomp g := by
  refine ext_apply (fun m k y κ => ?_) fun m k y κ e h => ?_
  · obtain ⟨_ | x⟩ := y
    · exact (hom_base_apply g m k).symm
    · rfl
  · obtain ⟨_ | x⟩ := y
    · exact (hom_base_apply g (m + 1) k).symm
    · rfl

/-- The bijection is natural in the Γ-space. -/
theorem ofMapping_source (α : B ⟶ A)
    (ψ : A ⊗ (Functor.const SegalGamma).obj L ⟶ mappingGamma.obj K) :
    ofMapping ((α ▷ (Functor.const SegalGamma).obj L) ≫ ψ) =
      source (deloopingSpectrumSSet.map α) (ofMapping ψ) := by
  refine ext_apply (fun m k y κ => ?_) fun m k y κ e h => ?_ <;> obtain ⟨_ | x⟩ := y <;> rfl

end CobordismProgram
