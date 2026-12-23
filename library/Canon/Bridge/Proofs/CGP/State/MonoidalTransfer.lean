/-
Monoidality of the graded vector spaces from that of the other part of the library.
-/
import Canon.Bridge.Proofs.CGP.State.Cylinder.Decorations
import Canon.Bridge.Proofs.CGP.State.GradedTensor
import Canon.Bridge.Proofs.CGP.State.MultidegreeTransfer
import Canon.Bridge.Proofs.CGP.State.RelabelProduct
import Canon.Bridge.Proofs.CGP.State.SurfaceSum
import Canon.CGP.CobordismFunctor
import Canon.CGP.GradedStateSpace
import Canon.Other.Proofs.TQFT.NonSemisimple.CoherenceMaps

/-!
# Transfer of the monoidal structure

Isomorphisms of the total spaces `⨁ m, V(S ⊔ Ŝ₋ₘ)` with the graded state spaces of the other
part of the library, which negate degrees and multidegrees and intertwine the maps of a translation of
cobordisms, carry the monoidal functor there to one here: the product is, on each pair of degrees,
the product there times a cocycle of nonzero scalars.

## Main results

* `CGP.exists_productIso_other`: the isomorphisms `P^⊔` from the product.
* `CGP.exists_monoidalTransfer`: the conditions of a monoidal functor, finite dimensionality and
  the spans of the parts of multidegrees.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct DirectSum
open CategoryTheory MonoidalCategory GradedObject.Monoidal
open CGP.RelabelProduct

namespace CGP

variable {r : ℕ} [r.AtLeastTwo] {P : Canon.StatePairing r}

/-- The map of a relabelling keeps the degree. -/
theorem exists_relabelMap_lof {S T : Canon.DecoratedSurface r}
    {F : Canon.gradedStateSpace P S →ₗ[ℂ] Canon.gradedStateSpace P T}
    {M : Canon.DecoratedCobordism S T} (hF : Canon.IsGradedStateSpaceMap P M F) (m : ℤ) (x) :
    ∃ z, F (DirectSum.lof ℂ ℤ _ m x) = DirectSum.lof ℂ ℤ _ m z := by
  obtain ⟨I, K, f, -, -, -, h⟩ := hF m
  exact ⟨f x, h x⟩

/-- The product of the other part of the library adds degrees. -/
theorem exists_pantsProduct_lof {S T : Canon.DecoratedSurface r}
    {F : Canon.gradedStateSpace P S ⊗[ℂ] Canon.gradedStateSpace P T →ₗ[ℂ]
      Canon.gradedStateSpace P (S.disjointUnion T)}
    (hF : Canon.IsPantsProduct P S T F) (m n : ℤ) (x y) :
    ∃ z, F (DirectSum.lof ℂ ℤ _ m x ⊗ₜ[ℂ] DirectSum.lof ℂ ℤ _ n y) =
      DirectSum.lof ℂ ℤ _ (m + n) z := by
  classical
  let K := LinearMap.range (DirectSum.lof ℂ ℤ
    (fun j ↦ Canon.decoratedStateSpace P ((S.disjointUnion T).disjointUnion
      (Canon.DecoratedSurface.gradingSphere r (-j)))) (m + n))
  suffices h : F (DirectSum.lof ℂ ℤ _ m x ⊗ₜ[ℂ] DirectSum.lof ℂ ℤ _ n y) ∈ K from
    h.imp fun _ hz ↦ hz.symm
  refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ ?_) (fun a v _ hv ↦ ?_)
    (show x ∈ Submodule.span ℂ (Set.range (Canon.universalSpace.vector _)) by
      rw [Canon.universalSpace.span_vector]; trivial)
  · rintro _ ⟨W, rfl⟩
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ ?_) (fun a v _ hv ↦ ?_)
      (show y ∈ Submodule.span ℂ (Set.range (Canon.universalSpace.vector _)) by
        rw [Canon.universalSpace.span_vector]; trivial)
    · rintro _ ⟨W', rfl⟩
      obtain ⟨X, hX⟩ := Canon.exists_isProductState Canon.DecoratedCobordism.exists_isComposite
        (Canon.DecoratedCobordism.exists_isPants_degrees r) W W'
      exact ⟨_, (hF.1 m n W W' X hX).symm⟩
    · rw [map_add, TensorProduct.tmul_add, map_add]; exact K.add_mem ha hb
    · rw [map_smul, TensorProduct.tmul_smul, map_smul]; exact K.smul_mem a hv
  · rw [map_add, TensorProduct.add_tmul, map_add]; exact K.add_mem ha hb
  · rw [map_smul, ← TensorProduct.smul_tmul', map_smul]; exact K.smul_mem a hv

variable [∀ S : Canon.DecoratedSurface r, Module.Finite ℂ (Canon.gradedStateSpace P S)]
  {Pt : ∀ S T : Canon.DecoratedSurface r,
    Canon.gradedStateSpace P S ⊗[ℂ] Canon.gradedStateSpace P T →ₗ[ℂ]
      Canon.gradedStateSpace P (S.disjointUnion T)}
  {u : ℂ →ₗ[ℂ] Canon.gradedStateSpace P (Canon.DecoratedSurface.empty r)}
  (hF : Canon.IsMonoidalFunctor (V := Canon.gradedStateSpace P) (Canon.gradedMultidegreePart P)
    (fun _ _ M F ↦ Canon.IsGradedStateSpaceMap P M F) Pt u)
  (hPt : ∀ S T, Canon.IsPantsProduct P S T (Pt S T))

variable [NeZero r]
  (E : ∀ S : DecoratedSurface r,
    (⨁ m : ℤ, StateSpace r (S.sum (sphere r (-m)))) ≃ₗ[ℂ] Canon.gradedStateSpace P S.toOther)

/-- The product of the total spaces. -/
def totalProduct (S T : DecoratedSurface r) :
    (⨁ m : ℤ, StateSpace r (S.sum (sphere r (-m)))) →ₗ[ℂ]
      (⨁ n : ℤ, StateSpace r (T.sum (sphere r (-n)))) →ₗ[ℂ]
        ⨁ j : ℤ, StateSpace r ((S.sum T).sum (sphere r (-j))) :=
  ((product hF (S.toOtherSum T).symm).compl₁₂ (E S).toLinearMap (E T).toLinearMap).compr₂
    (E (S.sum T)).symm.toLinearMap

theorem equiv_totalProduct (S T : DecoratedSurface r) (x y) :
    E (S.sum T) (totalProduct hF E S T x y) = product hF (S.toOtherSum T).symm (E S x) (E T y) :=
  (E (S.sum T)).apply_symm_apply _

variable {c : ℤ → ℤ → ℂ}
  (hE : ∀ S (m : ℤ) x, ∃ z, E S (DirectSum.lof ℂ ℤ _ m x) = DirectSum.lof ℂ ℤ _ (-m) z)

omit [∀ S : Canon.DecoratedSurface r, Module.Finite ℂ (Canon.gradedStateSpace P S)] in
include hE in
/-- An element whose image has one degree has the opposite degree. -/
theorem exists_eq_lof_of_equiv {S : DecoratedSurface r} {m : ℤ}
    {v : ⨁ m : ℤ, StateSpace r (S.sum (sphere r (-m)))} {w}
    (h : E S v = DirectSum.lof ℂ ℤ _ (-m) w) : ∃ z, v = DirectSum.lof ℂ ℤ _ m z := by
  classical
  let p := DirectSum.lof ℂ ℤ (fun m ↦ StateSpace r (S.sum (sphere r (-m)))) m ∘ₗ
    DirectSum.component ℂ ℤ (fun m ↦ StateSpace r (S.sum (sphere r (-m)))) m
  let p' := DirectSum.lof ℂ ℤ (fun i ↦ Canon.decoratedStateSpace P (S.toOther.disjointUnion
    (Canon.DecoratedSurface.gradingSphere r (-i)))) (-m) ∘ₗ DirectSum.component ℂ ℤ
      (fun i ↦ Canon.decoratedStateSpace P (S.toOther.disjointUnion
        (Canon.DecoratedSurface.gradingSphere r (-i)))) (-m)
  have hp : (E S).toLinearMap ∘ₗ p = p' ∘ₗ (E S).toLinearMap :=
    DirectSum.linearMap_ext ℂ fun i ↦ LinearMap.ext fun x ↦ by
      obtain ⟨z, hz⟩ := hE S i x
      simp only [p, p', LinearMap.comp_apply, LinearEquiv.coe_coe, hz]
      by_cases hi : i = m
      · subst hi
        rw [DirectSum.component.lof_self, DirectSum.component.lof_self, hz]
      · rw [DirectSum.component.of, dif_neg hi, DirectSum.component.of,
          dif_neg (show ¬ -i = -m by omega), map_zero, map_zero, map_zero]
  refine ⟨DirectSum.component ℂ ℤ _ m v, (E S).injective ((LinearMap.congr_fun hp v).trans ?_).symm⟩
  simp only [p', LinearMap.comp_apply, LinearEquiv.coe_coe, h, DirectSum.component.lof_self]

include hPt hE in
/-- The product of totals adds degrees. -/
theorem exists_totalProduct_lof (S T : DecoratedSurface r) (m n : ℤ) (x y) :
    ∃ z, totalProduct hF E S T (DirectSum.lof ℂ ℤ _ m x) (DirectSum.lof ℂ ℤ _ n y) =
      DirectSum.lof ℂ ℤ _ (m + n) z := by
  classical
  obtain ⟨a, ha⟩ := hE S m x
  obtain ⟨b, hb⟩ := hE T n y
  obtain ⟨d, hd⟩ := exists_pantsProduct_lof (hPt S.toOther T.toOther) (-m) (-n) a b
  obtain ⟨w, hw⟩ := exists_relabelMap_lof (isMap_relabelMap hF (S.toOtherSum T).symm) (-m + -n) d
  have key : product hF (S.toOtherSum T).symm (E S (DirectSum.lof ℂ ℤ _ m x))
      (E T (DirectSum.lof ℂ ℤ _ n y)) = DirectSum.lof ℂ ℤ _ (-m + -n) w := by
    rw [ha, hb, product_apply, hd, hw]
  have h' : E (S.sum T) (totalProduct hF E S T (DirectSum.lof ℂ ℤ _ m x)
      (DirectSum.lof ℂ ℤ _ n y)) = DirectSum.lof ℂ ℤ _ (-m + -n) w := by
    rw [equiv_totalProduct, key]
  have he : ∀ {i}, i = -m + -n → ∃ z, E (S.sum T) (totalProduct hF E S T
      (DirectSum.lof ℂ ℤ _ m x) (DirectSum.lof ℂ ℤ _ n y)) = DirectSum.lof ℂ ℤ _ i z := by
    rintro i rfl
    exact ⟨w, h'⟩
  obtain ⟨z, hz⟩ := he (show -(m + n) = -m + -n by ring)
  exact exists_eq_lof_of_equiv E hE hz

include hPt hE in
/-- The isomorphisms `P^⊔`: in the degrees `m`, `n` the product of the other part of the library times `c m n`. -/
theorem exists_productIso_other (hc : ∀ m n, c m n ≠ 0) (S T : DecoratedSurface r) :
    ∃ μ : GradedStateSpace S ⊗ GradedStateSpace T ≅ GradedStateSpace (S.sum T),
      GradedTransfer.IsProduct c (totalProduct hF E S T) μ.hom := by
  refine GradedTransfer.exists_productIso hc _ (exists_totalProduct_lof hF hPt E hE S T) ?_
  have h : TensorProduct.lift (totalProduct hF E S T) = (E (S.sum T)).symm.toLinearMap ∘ₗ
      TensorProduct.lift (product hF (S.toOtherSum T).symm) ∘ₗ
        (TensorProduct.congr (E S) (E T)).toLinearMap :=
    TensorProduct.ext' fun _ _ ↦ rfl
  rw [h]
  exact ((E (S.sum T)).symm.bijective.comp (bijective_lift_product hF _)).comp
    (TensorProduct.congr (E S) (E T)).bijective

variable {map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T →
    (GradedStateSpace S ⟶ GradedStateSpace T)}
  {Φ : ∀ ⦃S T : DecoratedSurface r⦄, DecoratedCobordism S T →
    Canon.DecoratedCobordism S.toOther T.toOther}
  (hmap : ∀ {S T : DecoratedSurface r} (M : DecoratedCobordism S T) G,
    Canon.IsGradedStateSpaceMap P (Φ M) G →
      GradedTransfer.IsTotal ((E T).symm.toLinearMap ∘ₗ G ∘ₗ (E S).toLinearMap) (map M))

include hF hmap in
/-- The map of a cobordism on totals is the map of its translation carried back. -/
theorem exists_isTotal {S T : DecoratedSurface r} (M : DecoratedCobordism S T) :
    ∃ G, Canon.IsGradedStateSpaceMap P (Φ M) G ∧
      GradedTransfer.IsTotal ((E T).symm.toLinearMap ∘ₗ G ∘ₗ (E S).toLinearMap) (map M) := by
  obtain ⟨G, hG⟩ := hF.exists_map _ _ (Φ M)
  exact ⟨G, hG, hmap M G hG⟩

variable (hunion : ∀ {S S' T T' : DecoratedSurface r} (M : DecoratedCobordism S T)
    (M' : DecoratedCobordism S' T') (X : DecoratedCobordism (S.sum S') (T.sum T')),
    M.IsDisjointUnion M' X →
      ((Φ X).relabel (T.toOtherSum T')).IsDiffeomorphic
        (((Φ M).disjointSum (Φ M')).relabelIn (S.toOtherSum S')))
  (hcyl : ∀ {S T : DecoratedSurface r} (M : DecoratedCobordism S T)
    (φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier), M.IsMappingCylinder φ →
      ∀ L : Canon.DecoratedSurface.Relabelling S.toOther T.toOther, L.toDiffeomorph = φ →
        (Φ M).IsDiffeomorphic (S.toOther.identityCylinder.relabel L))
  (hpart : ∀ (S : DecoratedSurface r) (k : Fin S.numComponentsB → ℤ) (m : ℤ) (hm : ∑ i, k i = m),
    (gradedMultidegreePart S k m hm).map ((E S).toLinearMap ∘ₗ DirectSum.lof ℂ ℤ _ m) =
      Canon.gradedMultidegreePart P S.toOther fun i ↦ -k i)

include hcyl hmap hF in
/-- The map of a mapping cylinder on totals is that of a relabelling by its diffeomorphism. -/
theorem isTotal_relabelMap {S T : DecoratedSurface r} {M : DecoratedCobordism S T}
    {φ : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier} (hM : M.IsMappingCylinder φ)
    (L : Canon.DecoratedSurface.Relabelling S.toOther T.toOther) (hL : L.toDiffeomorph = φ) :
    GradedTransfer.IsTotal
      ((E T).symm.toLinearMap ∘ₗ relabelMap hF L ∘ₗ (E S).toLinearMap) (map M) := by
  obtain ⟨G, hG, hGM⟩ := exists_isTotal hF E hmap M
  exact relabelMap_eq hF (hcyl M φ hM L hL) hG ▸ hGM

include hPt hE hmap hunion hcyl hpart in
/-- **Transfer of monoidality.**  With nonzero scalars `c` that form a cocycle and are `c 0 0` when
one degree vanishes, and `c 0 0 * β = 1`, there are isomorphisms `μ`, the product of the other
part of the library times `c`, and `ε`, `β` times the unit of the other part of the library, which make the functor
monoidal; the spaces are finite dimensional and `μ` carries the parts of two multidegrees onto
that of their concatenation. -/
theorem exists_monoidalTransfer (hr : ¬ 4 ∣ r) (hP : Canon.IsStatePairing P)
    (hu : Canon.IsUnitMap P u) (hfun : IsCobordismFunctor GradedStateSpace map)
    (hc : ∀ m n, c m n ≠ 0) (hcl : ∀ n, c 0 n = c 0 0) (hcr : ∀ n, c n 0 = c 0 0) {β : ℂ}
    (hβ : c 0 0 * β = 1)
    (hcc : ∀ l m n, c l m * c (l + m) n = c m n * c l (m + n)) :
    ∃ (μ : ∀ S T : DecoratedSurface r,
        GradedStateSpace S ⊗ GradedStateSpace T ≅ GradedStateSpace (S.sum T))
      (ε : 𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) ≅
        GradedStateSpace (DecoratedSurface.empty r)),
      (∀ (S T : DecoratedSurface r) (m n j : ℤ) (h : m + n = j)
        (x : StateSpace r (S.sum (sphere r (-m)))) (y : StateSpace r (T.sum (sphere r (-n)))),
        E (S.sum T) (DirectSum.lof ℂ ℤ _ j
          ((ιTensorObj (GradedStateSpace S) (GradedStateSpace T) m n j h ≫ (μ S T).hom j).hom
            (x ⊗ₜ[ULift.{1} ℂ] y))) =
          c m n • product hF (S.toOtherSum T).symm (E S (DirectSum.lof ℂ ℤ _ m x))
            (E T (DirectSum.lof ℂ ℤ _ n y))) ∧
      E (DecoratedSurface.empty r) (DirectSum.lof ℂ ℤ _ 0
          ((tensorUnit₀.inv ≫ ε.hom 0).hom (1 : ULift.{1} ℂ))) =
        β • relabelMap hF (DecoratedSurface.empty r).toOtherEmpty.symm (u 1) ∧
      IsMonoidalCobordismFunctor GradedStateSpace map μ ε ∧
      (∀ S : DecoratedSurface r,
        GradedObject.isFiniteDimensional ℤ (ULift.{1} ℂ) (GradedStateSpace S)) ∧
      ∀ (S T : DecoratedSurface r) (k : Fin S.numComponentsB → ℤ)
        (k' : Fin T.numComponentsB → ℤ) (d : ℤ) (h : ∑ i, k i + ∑ i, k' i = d)
        (h' : ∑ i, Fin.append k k' i = d),
        Submodule.span ℂ
            {z : StateSpace r ((S.sum T).sum (sphere r (-d))) |
              ∃ x ∈ gradedMultidegreePart S k (∑ i, k i) rfl,
              ∃ y ∈ gradedMultidegreePart T k' (∑ i, k' i) rfl,
                (ιTensorObj (GradedStateSpace S) (GradedStateSpace T)
                  (∑ i, k i) (∑ i, k' i) d h ≫ (μ S T).hom d).hom (x ⊗ₜ[ULift.{1} ℂ] y) = z} =
          gradedMultidegreePart (S.sum T) (Fin.append k k') d h' := by
  classical
  choose μ hμ using exists_productIso_other hF hPt E hE hc
  have hG := equiv_totalProduct hF E
  -- the unit
  let Z := (DecoratedSurface.empty r).toOtherEmpty.symm
  let w := β • relabelMap hF Z (u 1)
  obtain ⟨a, ha⟩ : ∃ a, w = DirectSum.lof ℂ ℤ _ 0 a := by
    obtain ⟨X, hX⟩ := hu.1
    obtain ⟨b, hb⟩ := exists_relabelMap_lof (isMap_relabelMap hF Z) 0
      (Canon.universalSpace.vector (P _) X)
    refine ⟨β • b, ?_⟩
    show β • relabelMap hF Z (u 1) = _
    rw [hu.2 X hX, hb, map_smul]
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, E (DecoratedSurface.empty r) (DirectSum.lof ℂ ℤ _ 0 u₀) = w := by
    obtain ⟨z, hz⟩ := exists_eq_lof_of_equiv E hE (m := 0)
      (v := (E (DecoratedSurface.empty r)).symm w) (w := a)
      (((E _).apply_symm_apply w).trans ha)
    exact ⟨z, by rw [← hz, LinearEquiv.apply_symm_apply]⟩
  obtain ⟨ε, hε⟩ := GradedTransfer.exists_unitIso
    (C := fun m ↦ StateSpace r ((DecoratedSurface.empty r).sum (sphere r (-m)))) u₀ (by
      have h : (fun t : ℂ ↦ t • DirectSum.lof ℂ ℤ _ 0 u₀) =
          (E (DecoratedSurface.empty r)).symm ∘ relabelMap hF Z ∘ u ∘ fun t ↦ t * β :=
        funext fun t ↦ by
          rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,
            LinearEquiv.eq_symm_apply, map_smul, hu₀]
          show t • β • relabelMap hF Z (u 1) = _
          rw [smul_smul, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
      rw [h]
      exact (E _).symm.bijective.comp ((bijective_relabelMap hF Z).comp
        (hF.bijective_unit.comp (Equiv.mulRight₀ β (right_ne_zero_of_mul_eq_one hβ)).bijective)))
  refine ⟨μ, ε, fun S T m n j h x y ↦ ?_, (congrArg _ (congrArg _ hε)).trans hu₀,
    { toIsCobordismFunctor := hfun
      μ_natural := fun {S T S' T'} M M' X hX ↦ ?_
      associativity := fun S T U A hA ↦ ?_
      left_unitality := fun S L hL ↦ ?_
      right_unitality := fun S R hR ↦ ?_ },
    fun S ↦ GradedTransfer.isFiniteDimensional_gr (Module.Finite.equiv (E S).symm),
    fun S T k k' d h h' ↦ ?_⟩
  · show E (S.sum T) (DirectSum.lof ℂ ℤ _ j (((μ S T).hom j).hom _)) = _
    exact (congrArg _ (hμ S T m n j h x y)).trans ((map_smul _ _ _).trans
      (congrArg _ (hG _ _ _ _)))
  · obtain ⟨F, hF₁, h₁⟩ := exists_isTotal hF E hmap M
    obtain ⟨F', hF₂, h₂⟩ := exists_isTotal hF E hmap M'
    obtain ⟨H, hH, h₃⟩ := exists_isTotal hF E hmap X
    refine GradedTransfer.natural (hμ S S') (hμ T T') h₁ h₂ h₃ fun x y ↦ (E _).injective ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hG, LinearEquiv.apply_symm_apply]
    exact RelabelProduct.natural hF (hunion M M' X hX)
      (fun p ↦ (S.toOtherSum S').toDiffeomorph.apply_symm_apply p)
      (fun p ↦ (T.toOtherSum T').toDiffeomorph.symm_apply_apply p) hF₁ hF₂ hH _ _
  · have h₁ := isTotal_relabelMap hF E hmap hcyl hA _ (S.toOtherAssoc_toDiffeomorph T U)
    refine GradedTransfer.associativity hcc (hμ S T) (hμ (S.sum T) U) (hμ T U) (hμ S (T.sum U))
      h₁ fun x y z ↦ (E _).injective ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hG, LinearEquiv.apply_symm_apply]
    exact RelabelProduct.associativity hF
      (by rintro ((p | p) | p) <;> rfl) _ _ _
  · have h₁ := isTotal_relabelMap hF E hmap hcyl hL _ S.toOtherEmptySurfaceSum_toDiffeomorph
    refine GradedTransfer.left_unitality hcl (hμ _ S) hε h₁ fun y ↦ (E _).injective ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hG, hu₀, LinearEquiv.apply_symm_apply,
      map_smul, w, LinearMap.smul_apply, smul_smul, hβ, one_smul]
    exact RelabelProduct.left_unitality hF Z (fun x ↦ rfl) _
  · have h₁ := isTotal_relabelMap hF E hmap hcyl hR _ S.toOtherSumEmptySurface_toDiffeomorph
    refine GradedTransfer.right_unitality hcr (hμ S _) hε h₁ fun y ↦ (E _).injective ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hG, hu₀, LinearEquiv.apply_symm_apply,
      map_smul, w, smul_smul, hβ, one_smul]
    exact RelabelProduct.right_unitality hF Z (fun x ↦ rfl) _
  · refine GradedTransfer.span_product_eq hc (hμ S T) h _ _ _ ?_
    refine Submodule.map_injective_of_injective (f := (E (S.sum T)).toLinearMap)
      (E (S.sum T)).injective ?_
    rw [Submodule.map_span, ← Submodule.map_comp, hpart (S.sum T) (Fin.append k k') d h']
    let L := (S.toOtherSum T).symm
    have hj : (fun i ↦ -Fin.append k k' i) = Fin.append (fun i ↦ -k i) (fun i ↦ -k' i) :=
      funext fun i ↦ Fin.addCases (fun a ↦ by simp) (fun b ↦ by simp) i
    have hpartC : (Canon.gradedMultidegreePart P (S.toOther.disjointUnion T.toOther)
        (Fin.append (fun i ↦ -k i) fun i ↦ -k' i)).map (relabelMap hF L) =
        Canon.gradedMultidegreePart P (S.sum T).toOther fun i ↦ -Fin.append k k' i := by
      refine Eq.trans ?_ (congrArg (Canon.gradedMultidegreePart P (S.sum T).toOther) hj.symm)
      refine hP.map_gradedMultidegreePart_relabel hr L (Equiv.refl _) (fun i ↦ ?_)
        (isMap_relabelMap hF L) (isMap_relabelMap hF L.symm) (fun y ↦ ?_) _
      · exact (S.toOtherSum T).toDiffeomorph.symm_apply_eq.2
          (DecoratedSurface.toOtherSum_basePoint S T i).symm
      · exact LinearMap.congr_fun ((relabelMap_trans hF L.symm L).symm.trans
          (relabelMap_self hF fun x ↦ L.toDiffeomorph.apply_symm_apply x)) y
    rw [← RelabelProduct.span_product_eq hF hpartC, ← hpart S k _ rfl, ← hpart T k' _ rfl]
    refine congrArg _ (Set.ext fun z ↦ ⟨?_, ?_⟩)
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, (hG _ _ _ _).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, y, hy, rfl⟩, hG _ _ _ _⟩

end CGP

end
