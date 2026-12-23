/-
An orbifold theory agrees with a theory with which it agrees on closings.
-/
import Canon.Bordism.Glue
import Canon.Lemmas.DGGPR.MappingCylinder
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Spanning

/-!
# Comparison through closings

Let a family of surfaces with chosen vectors in both theories be closed under unions, and let its
images under bordisms span the spaces of a second theory and separate their points.  A state sum
agrees with that theory as soon as it has spaces no bigger and gives the chosen vectors the same
numbers under bordisms to the empty surface: the vectors of the other surfaces, their pairings
and naturality are then forced.

## Main results

* `FieldTheoryResults.Orbifold.exists_extended_isGluing`: extended bordisms compose.
* `FieldTheoryResults.Orbifold.map_plain_id`, `map_plain_comp`, `map_plain_sum`: a theory on plain bordisms.
* `FieldTheoryResults.Orbifold.IsStateSum.isMonoidallyIsomorphic_of_closings`: the criterion.
-/

open scoped Manifold TensorProduct
open CategoryTheory MonoidalCategory DGGPR DefectTQFT

noncomputable section

universe v u u' w

namespace FieldTheoryResults.Orbifold

open BordismB (ExtendedSurface ExtendedBordismB)

/-- Any two composable extended bordisms have a gluing. -/
theorem exists_extended_isGluing {S S' S'' : ExtendedSurface} (W : ExtendedBordismB S S')
    (W' : ExtendedBordismB S' S'') :
    ∃ (X : ExtendedBordismB S S'') (j₁ : W.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : W'.toBordismB.carrier → X.toBordismB.carrier), W.IsGluing W' X j₁ j₂ := by
  obtain ⟨B, j₁, j₂, hg⟩ := BordismB.exists_isGluing W.toBordismB W'.toBordismB
  obtain ⟨β, hβ, -⟩ := S'.isLagrangian
  exact ⟨⟨B, W.weight + W'.weight - β.maslovIndexB (W.toBordismB.pushLagrangian S.lagrangian)
    S'.lagrangian (W'.toBordismB.pullLagrangian S''.lagrangian)⟩, j₁, j₂, hg, β, hβ, rfl⟩

section Plain

variable {k : Type v} [Field k] {C' : Type u'} [Category.{v} C'] [MonoidalCategory C']
  [BraidedCategory C'] [RightRigidCategory C'] [Preadditive C'] [Linear k C'] {θ' : 𝟭 C' ≅ 𝟭 C'}
  {r' : k} (Z' : RTTheory k θ' r')

/-- A theory gives the identity to the cylinder without ribbons. -/
theorem map_plain_id (S : ExtendedSurface) :
    Z'.map (plainBordism (trivialCylinder S)) = 𝟙 _ := by
  refine Z'.isGraphTQFT.1.map_id _ _ ⟨BordismB.cylinderDiffeomorph S.surface,
    CGP.isCylinderMap_cylinder _, ?_, rfl⟩
  refine (CobordismGraph.figure_withoutRibbons rfl rfl _).trans (Prod.ext ?_ rfl)
  refine (Set.eq_empty_of_forall_notMem ?_).symm
  rintro z ⟨p, hp, -⟩
  exact hp

/-- A theory composes bordisms without ribbons. -/
theorem map_plain_comp {S S' S'' : ExtendedSurface} {W : ExtendedBordismB S S'}
    {W' : ExtendedBordismB S' S''} {X : ExtendedBordismB S S''}
    {j₁ : W.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W'.toBordismB.carrier → X.toBordismB.carrier} (h : W.IsGluing W' X j₁ j₂) :
    Z'.map (plainBordism X) = Z'.map (plainBordism W) ≫ Z'.map (plainBordism W') := by
  have hs : ∀ {S S' : ExtendedSurface} (W : ExtendedBordismB S S'),
      (plainBordism (C := C') W).graph.support = ∅ := fun W =>
    CobordismGraph.support_withoutRibbons (S := DecoratedSurface.ofExtended _)
      (S' := DecoratedSurface.ofExtended _) rfl rfl W.toBordismB
  have hf : ∀ {S S' : ExtendedSurface} (W : ExtendedBordismB S S'),
      (plainBordism (C := C') W).graph.figure = (∅, ∅) := fun W =>
    CobordismGraph.figure_withoutRibbons (S := DecoratedSurface.ofExtended _)
      (S' := DecoratedSurface.ofExtended _) rfl rfl W.toBordismB
  refine Z'.isGraphTQFT.1.map_comp _ _ _ ⟨j₁, j₂, h.1, ?_, ?_, ?_, h.2⟩
  · rw [hs, hs, hs]
    refine ((congrArg₂ (· ∪ ·) ?_ ?_).trans (Set.union_empty ∅)).symm <;>
      exact Set.image_empty _
  · rw [hf, hf, hf]
    exact (Set.eq_empty_of_forall_notMem fun z hz => hz.1).trans
      ((congrArg₂ (· ∪ ·) (Set.image_empty _) (Set.image_empty _)).trans (Set.union_empty ∅)).symm
  · rw [hf, hf, hf]
    exact ((congrArg₂ (· ∪ ·) (Set.image_empty _) (Set.image_empty _)).trans
      (Set.union_empty ∅)).symm

/-- A theory takes unions of bordisms without ribbons to products. -/
theorem map_plain_sum {S T S' T' : ExtendedSurface} (W : ExtendedBordismB S T)
    (W' : ExtendedBordismB S' T') :
    (Z'.map (plainBordism W) ⊗ₘ Z'.map (plainBordism W')) ≫ (Z'.μ _ _).hom ≫
        eqToHom (congrArg Z'.obj (ofExtended_sum T T')) =
      (Z'.μ _ _).hom ≫ eqToHom (congrArg Z'.obj (ofExtended_sum S S')) ≫
        Z'.map (plainBordism (W.sum W')) := by
  have hS : ((DecoratedSurface.ofExtended (C := C') S).sum
      (DecoratedSurface.ofExtended S')).marks = ∅ := by
    rw [ofExtended_sum]; rfl
  have hT : ((DecoratedSurface.ofExtended (C := C') T).sum
      (DecoratedSurface.ofExtended T')).marks = ∅ := by
    rw [ofExtended_sum]; rfl
  let X : DecoratedCobordism
      ((DecoratedSurface.ofExtended (C := C') S).sum (DecoratedSurface.ofExtended S'))
      ((DecoratedSurface.ofExtended (C := C') T).sum (DecoratedSurface.ofExtended T')) :=
    DecoratedCobordism.plain hS hT (W.toBordismB.sum W'.toBordismB) (W.weight + W'.weight)
  have hu : (plainBordism W).IsDisjointUnion (plainBordism W') X := by
    have hX : X.graph.figure = (∅, ∅) := CobordismGraph.figure_withoutRibbons hS hT _
    have hf : ∀ {S S' : ExtendedSurface} (W : ExtendedBordismB S S'),
        (plainBordism (C := C') W).graph.figure = (∅, ∅) := fun W =>
      CobordismGraph.figure_withoutRibbons (S := DecoratedSurface.ofExtended _)
      (S' := DecoratedSurface.ofExtended _) rfl rfl W.toBordismB
    refine ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, ?_, ?_, rfl⟩ <;>
    · rw [hX, hf, hf]
      exact ((congrArg₂ (· ∪ ·) (Set.image_empty _) (Set.image_empty _)).trans
        (Set.union_empty ∅)).symm
  rw [← Category.assoc, Z'.isGraphTQFT.1.μ_natural _ _ _ hu, Category.assoc]
  congr 1
  have key : ∀ {P Q P' Q' : DecoratedSurface C'} (hP : P = P') (hQ : Q = Q')
      (hP₀ : P.marks = ∅) (hQ₀ : Q.marks = ∅) (hP₁ : P'.marks = ∅) (hQ₁ : Q'.marks = ∅)
      (B : BordismB P.surface Q.surface) (B' : BordismB P'.surface Q'.surface), HEq B B' →
      ∀ n : ℤ, Z'.map (DecoratedCobordism.plain hP₀ hQ₀ B n) ≫ eqToHom (congrArg Z'.obj hQ) =
        eqToHom (congrArg Z'.obj hP) ≫ Z'.map (DecoratedCobordism.plain hP₁ hQ₁ B' n) := by
    intro P Q P' Q' hP hQ _ _ _ _ B B' hB n
    subst hP hQ
    obtain rfl := eq_of_heq hB
    simp
  exact key (ofExtended_sum S S') (ofExtended_sum T T') hS hT rfl rfl _ _ HEq.rfl _

end Plain

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {D : SpecialOrbifoldDatum k θ}
  {Z : RTTheory k θ r} {V : StateValues D Z} {C' : Type u'} [Category.{v} C']
  [MonoidalCategory C'] [BraidedCategory C'] [RightRigidCategory C'] [Preadditive C']
  [Linear k C'] {θ' : 𝟭 C' ≅ 𝟭 C'} {r' : k} {Z' : RTTheory k θ' r'}

/-- **Comparison through closings.**  Let a family of surfaces, closed under unions, have vectors
`v` in the spaces of `Z'`, whose images under bordisms span and separate the points, and vectors
`w` in those of the state sum, fixed by the cylinders.  If bordisms to the empty surface give `v`
and `w` the same numbers and the spaces of the state sum, which respects gluing and unions, are
no bigger, then every orbifold is monoidally isomorphic to `Z'`. -/
theorem IsStateSum.isMonoidallyIsomorphic_of_closings (hV : IsStateSum D Z V)
    (hcomp : ∀ {S S' S'' : ExtendedSurface} (W : ExtendedBordismB S S')
      (W' : ExtendedBordismB S' S'') (X : ExtendedBordismB S S'')
      (j₁ : W.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : W'.toBordismB.carrier → X.toBordismB.carrier), W.IsGluing W' X j₁ j₂ →
      ∀ τ σ τ', V W τ σ ≫ V W' σ τ' = V X τ τ')
    (hunion : ∀ {S T S' T' : ExtendedSurface} (W : ExtendedBordismB S T)
      (W' : ExtendedBordismB S' T') (τ : OrderedTriangulation S.surface)
      (σ : OrderedTriangulation T.surface) (τ' : OrderedTriangulation S'.surface)
      (σ' : OrderedTriangulation T'.surface) (τ'' : OrderedTriangulation (S.sum S').surface)
      (σ'' : OrderedTriangulation (T.sum T').surface),
      (∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) τ'' τ τ' a b) →
      (∃ a b, OrderedTriangulation.IsSum (X := T.surface) (Y := T'.surface) σ'' σ σ' a b) →
      ∀ (h : (D.dualSurface S τ).sum (D.dualSurface S' τ') = D.dualSurface (S.sum S') τ'')
        (h' : (D.dualSurface T σ).sum (D.dualSurface T' σ') = D.dualSurface (T.sum T') σ''),
        (V W τ σ ⊗ₘ V W' τ' σ') ≫ (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h') =
          (Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h) ≫ V (W.sum W') τ'' σ'')
    {I : Type w} (A : I → ExtendedSurface) (σ : ∀ i, OrderedTriangulation (A i).surface)
    (v : ∀ i, Z'.obj (DecoratedSurface.ofExtended (A i)))
    (w : ∀ i, Z.obj (D.dualSurface (A i) (σ i)))
    (hfix : ∀ i, (V (trivialCylinder (A i)) (σ i) (σ i)).hom (w i) = w i)
    (hadd : ∀ i i', ∃ (i'' : I) (P : ExtendedBordismB (A i'') ((A i).sum (A i'))),
      (Z'.map (plainBordism P)).hom (v i'') = ((Z'.μ _ _).hom ≫
        eqToHom (congrArg Z'.obj (ofExtended_sum (A i) (A i')))).hom (v i ⊗ₜ[k] v i') ∧
      ∀ τ'', (∃ a b, OrderedTriangulation.IsSum (X := (A i).surface) (Y := (A i').surface)
          τ'' (σ i) (σ i') a b) →
        ∀ h : (D.dualSurface (A i) (σ i)).sum (D.dualSurface (A i') (σ i')) =
            D.dualSurface ((A i).sum (A i')) τ'',
          (V P (σ i'') τ'').hom (w i'') =
            ((Z.μ _ _).hom ≫ eqToHom (congrArg Z.obj h)).hom (w i ⊗ₜ[k] w i'))
    (hempty : ∃ (i : I) (P : ExtendedBordismB (A i) ExtendedSurface.empty),
      (Z'.map (plainBordism P)).hom (v i) = Z'.unit.hom.hom (1 : k) ∧
      ∀ τ (h : DecoratedSurface.empty = D.dualSurface ExtendedSurface.empty τ),
        (V P (σ i) τ).hom (w i) = (Z.unit.hom ≫ eqToHom (congrArg Z.obj h)).hom (1 : k))
    (hclose : ∀ i (W : ExtendedBordismB (A i) ExtendedSurface.empty) τ
      (h : DecoratedSurface.empty = D.dualSurface ExtendedSurface.empty τ),
      (eqToHom (congrArg Z.obj h.symm) ≫ Z.unit.inv).hom ((V W (σ i) τ).hom (w i)) =
        Z'.unit.inv.hom ((Z'.map (plainBordism W)).hom (v i)))
    (hspan : ∀ S, Submodule.span k (Set.range fun q : Σ i, ExtendedBordismB (A i) S =>
      (Z'.map (plainBordism q.2)).hom (v q.1)) = ⊤)
    (hsep : ∀ S a, (∀ (i : I) (W : ExtendedBordismB (S.sum (A i)) ExtendedSurface.empty),
      Z'.unit.inv.hom ((Z'.map (plainBordism W)).hom (((Z'.μ _ _).hom ≫
        eqToHom (congrArg Z'.obj (ofExtended_sum S (A i)))).hom (a ⊗ₜ[k] v i))) = 0) → a = 0)
    (hfin : ∀ S, Module.Finite k (Z'.obj (DecoratedSurface.ofExtended S)))
    (hrangeFin : ∀ S τ, Module.Finite k (LinearMap.range (V (trivialCylinder S) τ τ).hom))
    (hdim : ∀ S τ, Module.finrank k (LinearMap.range (V (trivialCylinder S) τ τ).hom) ≤
      Module.finrank k (Z'.obj (DecoratedSurface.ofExtended S)))
    (O : OrbifoldRTTheory D Z) : O.IsMonoidallyIsomorphic Z' := by
  let τ₀ := hV.base ExtendedSurface.empty
  let e₀ := hV.dualSurface_empty τ₀
  -- functionals: glue a member of the family and close
  let φ : ∀ S, (Σ i, ExtendedBordismB (S.sum (A i)) ExtendedSurface.empty) →
      (Z'.obj (DecoratedSurface.ofExtended S) →ₗ[k] k) := fun S l =>
    Z'.unit.inv.hom ∘ₗ (Z'.map (plainBordism l.2)).hom ∘ₗ ((Z'.μ _ _).hom ≫
      eqToHom (congrArg Z'.obj (ofExtended_sum S (A l.1)))).hom ∘ₗ
      (TensorProduct.mk k _ _).flip (v l.1)
  let ψ : ∀ S τ, (Σ i, ExtendedBordismB (S.sum (A i)) ExtendedSurface.empty) →
      (Z.obj (D.dualSurface S τ) →ₗ[k] k) := fun S τ l =>
    (eqToHom (congrArg Z.obj e₀.symm) ≫ Z.unit.inv).hom ∘ₗ
      (V l.2 (hV.unionTriangulation S (A l.1) τ (σ l.1)) τ₀).hom ∘ₗ
      (hV.unionIso S (A l.1) τ (σ l.1)).hom.hom ∘ₗ (TensorProduct.mk k _ _).flip (w l.1)
  refine hV.isMonoidallyIsomorphic_of_spanning (Z' := Z')
    (fun S => Σ i, ExtendedBordismB (A i) S)
    (fun S => Σ i, ExtendedBordismB (S.sum (A i)) ExtendedSurface.empty)
    (fun S q => (Z'.map (plainBordism q.2)).hom (v q.1)) φ hspan
    (fun S a ha => hsep S a fun i W => ha ⟨i, W⟩) hfin
    (fun S τ q => (V q.2 (σ q.1) τ).hom (w q.1)) ψ ?_ ?_ hrangeFin hdim ?_ ?_ ?_ O
  · rintro S τ ⟨j, W₁⟩ ⟨i, W⟩
    obtain ⟨i'', P, hPv, hPw⟩ := hadd j i
    obtain ⟨X, _, _, hX⟩ := exists_extended_isGluing P (W₁.sum (trivialCylinder (A i)))
    obtain ⟨Y, _, _, hY⟩ := exists_extended_isGluing X W
    let τ'' := hV.unionTriangulation S (A i) τ (σ i)
    let σ'' := hV.unionTriangulation (A j) (A i) (σ j) (σ i)
    have hd := hV.dualSurface_unionTriangulation (A j) (A i) (σ j) (σ i)
    have hd' := hV.dualSurface_unionTriangulation S (A i) τ (σ i)
    have e : (V X (σ i'') τ'').hom (w i'') =
        (hV.unionIso S (A i) τ (σ i)).hom.hom ((V W₁ (σ j) τ).hom (w j) ⊗ₜ[k] w i) := by
      have h1 := congrArg (fun f => ModuleCat.Hom.hom f (w j ⊗ₜ[k] w i))
        (hunion W₁ (trivialCylinder (A i)) (σ j) τ (σ i) (σ i) σ'' τ''
          (hV.isSum_unionTriangulation _ _ _ _) (hV.isSum_unionTriangulation _ _ _ _) hd hd')
      rw [← hcomp P (W₁.sum (trivialCylinder (A i))) X _ _ hX (σ i'') σ'' τ'', ModuleCat.comp_apply,
        hPw σ'' (hV.isSum_unionTriangulation _ _ _ _) hd]
      simpa [IsFoamSum.unionIso, hfix] using h1.symm
    have e' : (Z'.map (plainBordism X)).hom (v i'') = ((Z'.μ _ _).hom ≫
        eqToHom (congrArg Z'.obj (ofExtended_sum S (A i)))).hom
          ((Z'.map (plainBordism W₁)).hom (v j) ⊗ₜ[k] v i) := by
      have h1 := congrArg (fun f => ModuleCat.Hom.hom f (v j ⊗ₜ[k] v i))
        (map_plain_sum Z' W₁ (trivialCylinder (A i)))
      rw [map_plain_comp Z' hX, ModuleCat.comp_apply, hPv]
      simpa [map_plain_id] using h1.symm
    refine (congrArg (fun x => (eqToHom (congrArg Z.obj e₀.symm) ≫ Z.unit.inv).hom x)
      ?_).trans ((hclose i'' Y τ₀ e₀).trans (congrArg (fun x => Z'.unit.inv.hom x) ?_))
    · exact ((congrArg (fun x => (V W τ'' τ₀).hom x) e).symm.trans
        (congrArg (fun f => ModuleCat.Hom.hom f (w i'')) (hcomp X W Y _ _ hY (σ i'') τ'' τ₀)))
    · exact (congrArg (fun f => ModuleCat.Hom.hom f (v i'')) (map_plain_comp Z' hY)).trans
        (congrArg (fun x => (Z'.map (plainBordism W)).hom x) e')
  · rintro S τ ⟨j, W₁⟩
    exact ⟨(V W₁ (σ j) τ).hom (w j),
      congrArg (fun f => (ModuleCat.Hom.hom f) (w j)) (hV.comp_cylinder W₁ (σ j) τ τ)⟩
  · rintro S S' W τ τ' ⟨j, W₁⟩
    obtain ⟨X, _, _, hX⟩ := exists_extended_isGluing W₁ W
    exact ⟨⟨j, X⟩, by rw [map_plain_comp Z' hX]; rfl,
      by rw [← hcomp W₁ W X _ _ hX (σ j) τ τ']; rfl⟩
  · rintro S S' τ τ' τ'' hs h ⟨j, W₁⟩ ⟨j', W₂⟩
    obtain ⟨i'', P, hPv, hPw⟩ := hadd j j'
    obtain ⟨X, _, _, hX⟩ := exists_extended_isGluing P (W₁.sum W₂)
    let σ'' := hV.unionTriangulation (A j) (A j') (σ j) (σ j')
    have hd := hV.dualSurface_unionTriangulation (A j) (A j') (σ j) (σ j')
    refine ⟨⟨i'', X⟩, ?_, ?_⟩
    · have h1 := congrArg (fun f => ModuleCat.Hom.hom f (v j ⊗ₜ[k] v j')) (map_plain_sum Z' W₁ W₂)
      simp only [map_plain_comp Z' hX, ModuleCat.comp_apply, hPv]
      simpa using h1
    · have h1 := congrArg (fun f => ModuleCat.Hom.hom f (w j ⊗ₜ[k] w j'))
        (hunion W₁ W₂ (σ j) τ (σ j') τ' σ'' τ'' (hV.isSum_unionTriangulation _ _ _ _) hs hd h)
      simp only [← hcomp P (W₁.sum W₂) X _ _ hX (σ i'') σ'' τ'', ModuleCat.comp_apply,
        hPw σ'' (hV.isSum_unionTriangulation _ _ _ _) hd]
      simpa using h1
  · intro τ h
    obtain ⟨i, P, hPv, hPw⟩ := hempty
    exact ⟨⟨i, P⟩, hPv.symm, (hPw τ h).symm⟩

end FieldTheoryResults.Orbifold

end
