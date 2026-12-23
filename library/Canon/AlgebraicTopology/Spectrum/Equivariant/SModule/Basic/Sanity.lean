import Canon.AlgebraicTopology.Spectrum.Equivariant.SModule.Basic
import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.Monadic
import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.SubsetsNotUnital
import Canon.Lemmas.ComplementaryLemmas.EquivariantLSpectrum.Symmetry
import Canon.Topology.Category.GSpace.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Analysis.InnerProductSpace.l2Space

namespace CoordinateFree.SModuleSanity

universe u v

open CategoryTheory Limits HomotopicalAlgebra ContAction ContAction.Based

noncomputable section

/-- `ℤˣ` acts on `C₀(∗, ∗) = Multiplicative ℤ` by multiplication. -/
instance instMulActionC₀ (X Y : SingleObj (Multiplicative ℤ)) : MulAction ℤˣ (X ⟶ Y) where
  smul s m := Multiplicative.ofAdd ((s : ℤ) * Multiplicative.toAdd m)
  one_smul m := show Multiplicative.ofAdd (((1 : ℤˣ) : ℤ) * Multiplicative.toAdd m) = m by
    simp only [Units.val_one, one_mul, ofAdd_toAdd]
  mul_smul s t m := show Multiplicative.ofAdd (((s * t : ℤˣ) : ℤ) * Multiplicative.toAdd m) =
      Multiplicative.ofAdd ((s : ℤ) * ((t : ℤ) * Multiplicative.toAdd m)) by
    rw [Units.val_mul, mul_assoc]

theorem smul_C₀ (s : ℤˣ) {X Y : SingleObj (Multiplicative ℤ)} (m : X ⟶ Y) :
    Multiplicative.toAdd (s • m) = (s : ℤ) * Multiplicative.toAdd m := rfl

/-- `C₀` is a `ℤˣ`-category. -/
instance gCategoryC₀ : GCategory ℤˣ (SingleObj (Multiplicative ℤ)) where
  smul_id s X := by
    apply Multiplicative.toAdd.injective
    rw [smul_C₀, SingleObj.id_as_one]; simp only [toAdd_one, mul_zero]
  smul_comp s X Y Z f h := by
    apply Multiplicative.toAdd.injective
    rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul, toAdd_mul, smul_C₀, smul_C₀, smul_C₀,
      toAdd_mul, mul_add]

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The identity `G`-monad on a `G`-category. -/
def idGMonad (C : Type u) [Category.{v} C] [∀ X Y : C, MulAction G (X ⟶ Y)] [GCategory G C] :
    GMonad G C where
  toMonad := Monad.id C
  map_smul _ _ := rfl
  smul_η g X := GCategory.smul_id g X
  smul_μ g X := GCategory.smul_id g X

/-- The identity `G`-monad is a `G`-monad on `C₀`. -/
def idGMonadC₀ : GMonad ℤˣ (SingleObj (Multiplicative ℤ)) := idGMonad _

/-- The trivial algebra `(X, 𝟙)` of the identity `G`-monad. -/
def idAlgebra (C : Type u) [Category.{v} C] [∀ X Y : C, MulAction G (X ⟶ Y)] [GCategory G C]
    (X : C) : (idGMonad (G := G) C).Algebra :=
  ⟨⟨X, 𝟙 X, Category.comp_id _, rfl⟩, fun g => GCategory.smul_id g X⟩

/-- The trivial algebra on the object of `C₀`. -/
def idAlgebraC₀ : (idGMonad (G := ℤˣ) (SingleObj (Multiplicative ℤ))).Algebra :=
  idAlgebra _ (SingleObj.star _)

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

/-- Conjugation on `𝒫_G(X, Y)` is the library's `g f g⁻¹`. -/
theorem smul_eq_conjHom {X Y : GPrespectrumArrows 𝒰} (g : G) (f : X ⟶ Y) :
    g • f = GPrespectrum.conjHom X.toGPrespectrum Y.toGPrespectrum g f := rfl

/-- The arrows of `𝒫_G` fixed by conjugation are exactly the `G`-maps. -/
theorem smul_eq_self_iff {X Y : GPrespectrumArrows 𝒰} (f : X ⟶ Y) :
    (∀ g : G, g • f = f) ↔ ∀ V (g : G) x, f.map V (X.toGPrespectrum.act V g x) =
      Y.toGPrespectrum.act V g (f.map V x) := by
  constructor
  · intro h V g x
    have e := congrArg (fun k : X ⟶ Y => k.map V (X.toGPrespectrum.act V g x)) (h g)
    simp only [smul_eq_conjHom, GPrespectrum.conjHom, ContinuousMap.coe_mk] at e
    rw [← e, ← X.toGPrespectrum.act_mul, inv_mul_cancel, X.toGPrespectrum.act_one]
  · intro h g
    refine Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun x => ?_)
    show Y.toGPrespectrum.act V g (f.map V (X.toGPrespectrum.act V g⁻¹ x)) = f.map V x
    rw [h, ← Y.toGPrespectrum.act_mul, mul_inv_cancel, Y.toGPrespectrum.act_one]

/-- Every object of `𝒮_G` is a `G`-spectrum (agreement with `ObjectProperty.FullSubcategory`). -/
theorem isSpectrum_obj (X : GSpectrumArrows 𝒰) :
    GPrespectrum.IsSpectrum (ObjectProperty.FullSubcategory.obj X).toGPrespectrum :=
  X.2

/-- A topological `G`-category (`TopologicalGCategory`: jointly continuous action on compactly
generated weak Hausdorff hom-spaces, zero morphisms, continuous composition) is a `G`-category:
its `smul_id` and `smul_comp` are the laws of `GCategory`. -/
theorem gCategory_of_topologicalGCategory {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : C, MulAction G (X ⟶ Y)]
    [TopologicalGCategory G C] : GCategory G C :=
  ⟨TopologicalGCategory.smul_id, TopologicalGCategory.smul_comp⟩

/-- On `C₀` every `ℤˣ`-monad has trivial unit: `-η = η` forces `η = 1`. -/
theorem gMonad_η_C₀ (𝕃 : GMonad ℤˣ (SingleObj (Multiplicative ℤ))) (X) :
    Multiplicative.toAdd (𝕃.toMonad.η.app X) = 0 := by
  have h := congrArg Multiplicative.toAdd (𝕃.smul_η (-1) X)
  rw [smul_C₀, Units.val_neg, Units.val_one, neg_one_mul] at h
  omega

/-- The identity `G`-monad on `C₀` has unit `η = 1 = 𝟙`. -/
theorem idGMonadC₀_η :
    Multiplicative.toAdd (idGMonadC₀.toMonad.η.app (SingleObj.star _)) = 0 := rfl

omit [TopologicalSpace G] in
/-- The conjugate `g • f` of an arrow of `𝕃`-algebras is again an arrow of `𝕃`-algebras (the
`G`-space of arrows), since `𝕃` is a `G`-functor and `ξ, ξ'` are `G`-maps. -/
theorem conj_arrow {C : Type u} [Category.{v} C] [∀ X Y : C, MulAction G (X ⟶ Y)] [GCategory G C]
    {𝕃 : GMonad G C} {E E' : 𝕃.Algebra} (f : E ⟶ E') (g : G) :
    𝕃.toMonad.map (g • f.f) ≫ E'.a = E.a ≫ (g • f.f) := by
  have h := congrArg (g • ·) f.h
  simp only [GCategory.smul_comp, E.smul_a, E'.smul_a] at h
  rw [𝕃.map_smul, h]

omit [TopologicalSpace G] in
/-- The free algebra on `X` is `(𝕃X, μ_X)`. -/
theorem free_toAlgebra {C : Type u} [Category.{v} C] [∀ X Y : C, MulAction G (X ⟶ Y)]
    (𝕃 : GMonad G C) (X : C) : (𝕃.free.obj X).toAlgebra = 𝕃.toMonad.free.obj X := rfl

/-- On `C₀` the free algebra of the identity monad is `(∗, 1)`. -/
theorem free_idGMonadC₀ :
    Multiplicative.toAdd (idGMonadC₀.free.obj (SingleObj.star _)).a = 0 := rfl

section Model

variable {C : Type u} [Category.{v} C] (tensor : C ⥤ Based G ⥤ C)
  (ε : tensor.flip.obj (addBasepoint.obj (point G)) ≅ 𝟭 C)
  [∀ X, PreservesColimit (Functor.empty.{0} (Based G)) (tensor.obj X)] (S : ObjectProperty C)

/-- The generating q-cofibrations are monotone in the class `S`. -/
theorem generatingQCofibrationsOf_mono {S S' : ObjectProperty C} (h : S ≤ S') :
    generatingQCofibrationsOf tensor ε S ≤ generatingQCofibrationsOf tensor ε S' := by
  unfold generatingQCofibrationsOf
  rintro _ _ _ ⟨E⟩
  exact MorphismProperty.ofHoms.mk (⟨E.obj, h _ E.property⟩ : S'.FullSubcategory)

/-- The q-cofibrations are the retracts of the relative cell complexes on the generating
q-cofibrations. -/
theorem qCofibrationsOf_iff {X Y : C} (f : X ⟶ Y) :
    qCofibrationsOf tensor ε S f ↔ MorphismProperty.retracts (fun _ _ f =>
      IsRelativeCellComplex.{0, 0}
        (fun i : {a : Arrow C // generatingQCofibrationsOf tensor ε S a.hom} => i.1.hom) f) f :=
  Iff.rfl

/-- A retract of a q-cofibration is a q-cofibration. -/
theorem qCofibrationsOf_of_retract {X Y Z W : C} {f : X ⟶ Y} {f' : Z ⟶ W} (r : RetractArrow f f')
    (h : qCofibrationsOf tensor ε S f') : qCofibrationsOf tensor ε S f := by
  unfold qCofibrationsOf MorphismProperty.retracts at *
  obtain ⟨A, B, k, r', hk⟩ := h
  exact ⟨A, B, k, r.trans r', hk⟩

/-- Every q-cofibration is a generalized q-cofibration: `qCofibrationsOf` is monotone in `S` (the
cells of a relative cell complex re-indexed along the inclusion of generating sets). -/
theorem qCofibrationsOf_mono {S S' : ObjectProperty C} (h : S ≤ S') {X Y : C} {f : X ⟶ Y}
    (hf : qCofibrationsOf tensor ε S f) : qCofibrationsOf tensor ε S' f := by
  obtain ⟨A, B, k, r, J, _, _, _, _, ⟨c⟩⟩ := hf
  refine ⟨A, B, k, r, J, inferInstance, inferInstance, inferInstance, inferInstance, ⟨?_⟩⟩
  exact
    { toTransfiniteCompositionOfShape := c.toTransfiniteCompositionOfShape
      attachCells j hj := (c.attachCells j hj).reindexCellTypes _
        (fun i => ⟨i.1, generatingQCofibrationsOf_mono tensor ε h _ i.2⟩) fun _ => Iso.refl _ }

/-- Degenerate case: with no spheres there are no cells, so every q-cofibration is an
isomorphism (a retract of a transfinite composite of pushouts of empty coproducts). -/
theorem isIso_of_qCofibrationsOf_bot {X Y : C} {f : X ⟶ Y}
    (hf : qCofibrationsOf tensor ε ⊥ f) : IsIso f := by
  obtain ⟨A, B, k, r, J, _, _, _, _, ⟨c⟩⟩ := hf
  have : IsEmpty {a : Arrow C // generatingQCofibrationsOf tensor ε ⊥ a.hom} :=
    ⟨fun ⟨_, h⟩ => by obtain ⟨E, _⟩ := (MorphismProperty.ofHoms_iff _ _).1 h; exact E.2⟩
  have hle : (MorphismProperty.coproducts.{0} (MorphismProperty.ofHoms
      fun i : {a : Arrow C // generatingQCofibrationsOf tensor ε ⊥ a.hom} => i.1.hom)).pushouts ≤
      MorphismProperty.isomorphisms C := by
    have : MorphismProperty.IsStableUnderCoproducts.{0} (MorphismProperty.isomorphisms C) := {}
    rw [MorphismProperty.pushouts_le_iff, MorphismProperty.coproducts_le_iff]
    rintro _ _ _ ⟨a⟩
    exact isEmptyElim a
  have : IsIso k :=
    ((RelativeCellComplex.transfiniteCompositionOfShape _ c).ofLE hle).isIso
  exact MorphismProperty.of_retract (P := MorphismProperty.isomorphisms C) r this

/-- q-fibrations are antitone in `S`: every restricted q-fibration (right lifting property against
the generalized cells) is a q-fibration. -/
theorem qFibrationsOf_antitone {S S' : ObjectProperty C} (h : S ≤ S') {X Y : C} {f : X ⟶ Y}
    (hf : qFibrationsOf tensor ε S' f) : qFibrationsOf tensor ε S f := by
  refine MorphismProperty.antitone_rlp ?_ _ hf
  unfold generatingAcyclicQCofibrationsOf
  rintro _ _ _ ⟨E⟩
  exact MorphismProperty.ofHoms.mk (⟨E.obj, h _ E.property⟩ : S'.FullSubcategory)

/-- The q-fibrations are the maps with lifts against all inclusions `CE → CE ∧ I₊`. -/
theorem qFibrationsOf_iff {X Y : C} (f : X ⟶ Y) :
    qFibrationsOf tensor ε S f ↔ ∀ E : S.FullSubcategory,
      HasLiftingProperty (ε.inv.app ((tensor.obj E.obj).obj (Under.mk (cylinderEnd G 1))) ≫
        (tensor.obj _).map (addBasepoint.map (cylinderEnd G 0))) f := by
  refine ⟨fun h E => h _ (MorphismProperty.ofHoms.mk E), fun h _ _ g hg => ?_⟩
  obtain ⟨E⟩ := hg
  exact h E

/-- With no spheres every map is a q-fibration. -/
theorem qFibrationsOf_bot {X Y : C} (f : X ⟶ Y) : qFibrationsOf tensor ε ⊥ f :=
  (qFibrationsOf_iff tensor ε ⊥ f).2 fun E => False.elim E.2

end Model

end

end CoordinateFree.SModuleSanity

namespace CoordinateFree.SModuleSanity.Closed

open CategoryTheory OnePoint

noncomputable section

/-- `ℝ^∞`: the span of the standard basis vectors `eₙ` of `ℓ²(ℕ)`. -/
abbrev realInfty : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  Submodule.span ℝ (Set.range fun n : ℕ => lp.single 2 n (1 : ℝ))

theorem orthonormal_single : Orthonormal ℝ fun n : ℕ => lp.single 2 n (1 : ℝ) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : i = j
  · subst h
    simp only [Pi.single_eq_same, inner_self_eq_norm_sq_to_K, norm_one,
      RCLike.ofReal_real_eq_id, id_eq, one_pow, ↓reduceIte]
  · simp only [ne_eq, h, not_false_eq_true, Pi.single_eq_of_ne, RCLike.inner_apply,
      conj_trivial, mul_one, ↓reduceIte]

theorem isUniverse_realInfty : IsUniverse realInfty :=
  ⟨(rank_span orthonormal_single.linearIndependent).trans
    ((Cardinal.mk_range_eq _ orthonormal_single.linearIndependent.injective).trans
      Cardinal.mk_nat)⟩

/-- In a universe, every finite-dimensional inner-product space embeds isometrically orthogonally
to any finite-dimensional subspace. -/
theorem exists_isometry_orthogonal {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [IsUniverse U] (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (W : Submodule ℝ U) [FiniteDimensional ℝ W] :
    ∃ f : V →ₗᵢ[ℝ] U, ∀ v, f v ∈ Wᗮ := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hc : IsCompl W Wᗮ := Submodule.isCompl_orthogonal W
  have hr := Submodule.rank_sup_add_rank_inf_eq W Wᗮ
  rw [hc.sup_eq_top, hc.inf_eq_bot, rank_top, rank_bot, add_zero,
    IsUniverse.rank_eq_aleph0 (U := U)] at hr
  have hperp : (Module.finrank ℝ V : Cardinal) ≤ Module.rank ℝ Wᗮ := by
    by_contra h
    exact (Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 ℝ W)
      ((not_le.1 h).trans Cardinal.natCast_lt_aleph0)).ne hr.symm
  obtain ⟨s, hs, hli⟩ := le_rank_iff_exists_linearIndependent_finset.1 hperp
  have hS : Module.finrank ℝ (Submodule.span ℝ (s : Set Wᗮ)) = Module.finrank ℝ V := by
    rw [finrank_span_finset_eq_card hli, hs]
  let e : V ≃ₗᵢ[ℝ] Submodule.span ℝ (s : Set Wᗮ) := (stdOrthonormalBasis ℝ V).repr.trans
    ((stdOrthonormalBasis ℝ (Submodule.span ℝ (s : Set Wᗮ))).reindex (finCongr hS)).repr.symm
  exact ⟨Wᗮ.subtypeₗᵢ.comp ((Submodule.span ℝ (s : Set Wᗮ)).subtypeₗᵢ.comp e.toLinearIsometry),
    fun v => ((e v : Submodule.span ℝ (s : Set Wᗮ)) : Wᗮ).2⟩

/-- `ℝ^∞` with the trivial action of `ℤˣ`: a (non-complete) `ℤˣ`-universe. -/
def univR : GUniverse ℤˣ realInfty where
  act := 1
  continuous_act _ := continuous_const
  isUniverse := isUniverse_realInfty
  exists_invariant_le W hW := ⟨W, hW, fun _ _ hv => hv, le_rfl⟩
  exists_fixed := ⟨⟨lp.single 2 0 1, Submodule.subset_span (Set.mem_range_self 0)⟩,
    fun h => orthonormal_single.ne_zero 0 (congrArg Subtype.val h), fun _ => rfl⟩
  exists_copy V W hV hW _ :=
    let ⟨f, hf⟩ := @exists_isometry_orthogonal _ _ _ isUniverse_realInfty V _ _ hV W hW
    ⟨f, fun _ v v' h => show f v' = f v from congrArg f (Subtype.ext h), hf⟩

section Z

variable {U' : Type} [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] (𝒱 : GUniverse ℤˣ U')

theorem subsingleton_diff {V W : 𝒱.indexingSet} (hVW : V.1 = W.1) :
    Subsingleton ↥(W.1 ⊓ V.1ᗮ) := by
  refine ⟨fun a b => Subtype.ext ?_⟩
  have key : ∀ c : ↥(W.1 ⊓ V.1ᗮ), (c : U') = 0 := fun c => by
    have hc : (c : U') ∈ V.1 ⊓ V.1ᗮ := ⟨hVW.ge c.2.1, c.2.2⟩
    rw [Submodule.inf_orthogonal_eq_bot] at hc
    exact (Submodule.mem_bot ℝ).1 hc
  rw [key a, key b]

theorem discrete_diff {V W : 𝒱.indexingSet} (hVW : V.1 = W.1) :
    DiscreteTopology (ℤ × OnePoint ↥(W.1 ⊓ V.1ᗮ)) := by
  have := subsingleton_diff 𝒱 hVW
  have : Finite (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := inferInstanceAs (Finite (Option _))
  infer_instance

open scoped Classical in
/-- `i_{V,W} : ℤ ∧ S^{W-V} → ℤ`: the identification `ℤ ∧ S⁰ = ℤ` when `V = W`, else `∗`. -/
def zStr (V W : 𝒱.indexingSet) : C(ℤ × OnePoint ↥(W.1 ⊓ V.1ᗮ), ℤ) :=
  ⟨fun p => if V.1 = W.1 then p.2.elim 0 fun _ => p.1 else 0, by
    by_cases hVW : V.1 = W.1
    · have := discrete_diff 𝒱 hVW
      exact continuous_of_discreteTopology
    · simp only [hVW, ↓reduceIte]
      exact continuous_const⟩

theorem zStr_pos {V W : 𝒱.indexingSet} (hVW : V.1 = W.1) (p) :
    zStr 𝒱 V W p = p.2.elim 0 fun _ => p.1 := if_pos hVW

theorem zStr_neg {V W : 𝒱.indexingSet} (hVW : ¬ V.1 = W.1) (p) : zStr 𝒱 V W p = 0 :=
  if_neg hVW

theorem zStr_zero (V W : 𝒱.indexingSet) (a) : zStr 𝒱 V W (0, a) = 0 := by
  by_cases hVW : V.1 = W.1
  · rw [zStr_pos 𝒱 hVW]; cases a <;> rfl
  · exact zStr_neg 𝒱 hVW _

/-- The `ℤˣ`-prespectrum `Z`, every level `ℤ`, `u · n = u n`. -/
def zPre : GPrespectrum.{0, 0, 0} 𝒱 where
  space _ := ℤ
  base _ := 0
  structureMap V W _ := zStr 𝒱 V W
  structureMap_base V W _ a := zStr_zero 𝒱 V W a
  structureMap_infty V W _ x := by
    by_cases hVW : V.1 = W.1
    · rw [zStr_pos 𝒱 hVW]; rfl
    · exact zStr_neg 𝒱 hVW _
  structureMap_self V x := by rw [zStr_pos 𝒱 rfl]; rfl
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b := by
    by_cases e₁₂ : V₁.1 = V₂.1
    · rw [zStr_pos 𝒱 e₁₂]
      by_cases e₂₃ : V₂.1 = V₃.1
      · rw [zStr_pos 𝒱 e₂₃, zStr_pos 𝒱 (e₁₂.trans e₂₃)]; rfl
      · rw [zStr_neg 𝒱 e₂₃, zStr_neg 𝒱 (fun e => e₂₃ (e₁₂.symm.trans e))]
    · have e₁₃ : ¬ V₁.1 = V₃.1 := fun e => e₁₂ (le_antisymm h₁₂ (e ▸ h₂₃))
      rw [zStr_neg 𝒱 e₁₂, zStr_neg 𝒱 e₁₃, zStr_zero]
  act _ u n := (u : ℤ) * n
  continuous_act _ := continuous_of_discreteTopology
  act_one _ n := one_mul n
  act_mul _ u v n := by rw [Units.val_mul, mul_assoc]
  act_base _ u := mul_zero _
  structureMap_act V W _ u x a b _ := by
    by_cases hVW : V.1 = W.1
    · rw [zStr_pos 𝒱 hVW, zStr_pos 𝒱 hVW]; rfl
    · rw [zStr_neg 𝒱 hVW, zStr_neg 𝒱 hVW, mul_zero]

/-- `Z` as an object of `𝒫_{ℤˣ}`. -/
def zObj : GPrespectrumArrows 𝒱 := zPre 𝒱

/-- The arrow `n ↦ |n|` of `𝒫_{ℤˣ}(Z, Z)`: a map of prespectra, not a `ℤˣ`-map. -/
def absHom : zObj 𝒱 ⟶ zObj 𝒱 :=
  Prespectrum.Hom.mk (fun _ => ⟨fun n : ℤ => (|n| : ℤ), continuous_of_discreteTopology (α := ℤ)⟩)
    (fun _ => (abs_zero : |(0 : ℤ)| = 0)) (fun V W _ p => by
      obtain ⟨n, a⟩ := p
      change |zStr 𝒱 V W (n, a)| = zStr 𝒱 V W (|n|, a)
      by_cases hVW : V.1 = W.1
      · rw [zStr_pos 𝒱 hVW, zStr_pos 𝒱 hVW]
        cases a with
        | infty => exact abs_zero
        | coe _ => rfl
      · rw [zStr_neg 𝒱 hVW, zStr_neg 𝒱 hVW, abs_zero])

end Z

/-- Conjugation by `-1` moves `n ↦ |n|` (`((-1) • |·|)(1) = -|-1| = -1`), over the `ℤˣ`-universe
`ℝ^∞`: not every arrow of the `G`-category `𝒫_G` is fixed, so the fixed-arrow condition defining
the `G`-maps (`gMaps`) excludes something. -/
theorem neg_one_smul_absHom_ne : (-1 : ℤˣ) • absHom univR ≠ absHom univR := fun h => by
  have e := congrArg (fun f : zObj univR ⟶ zObj univR => f.map (GPrespectrum.zeroIndex univR)
    (1 : ℤ)) h
  change ((-1 : ℤˣ) : ℤ) * |(((-1 : ℤˣ)⁻¹ : ℤˣ) : ℤ) * 1| = |(1 : ℤ)| at e
  rw [inv_neg_one, Units.val_neg, Units.val_one, mul_one, abs_neg, abs_one] at e
  exact absurd e (by decide)

end

end CoordinateFree.SModuleSanity.Closed

namespace ComplementaryLemmas.SModuleSanity

open CategoryTheory CoordinateFree GLSpectrum

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

/-- Every map from an `𝕃`-prespectrum to an `𝕃`-spectrum that commutes with the linear isometries
factors uniquely through the spectrification. -/
theorem existsUnique_spectrification (D : GLPrespectrum 𝒰) (Z : GLSpectrum 𝒰) (f : D ⟶ Z.obj) :
    ∃! φ : spectrification.obj D ⟶ Z, spectrificationAdjunction.unit.app D ≫ φ.hom = f := by
  rw [unit_spectrification]
  exact (exists_spectrification D).choose_spec.choose_spec.2.2 Z f

/-- The map from an `𝕃`-prespectrum to its spectrification commutes with the linear isometries. -/
theorem unit_spectrification_isom (D : GLPrespectrum 𝒰) {V W : 𝒰.indexingSet}
    (p : ThomPoint V.1 W.1) (x : D.space V) :
    (spectrificationAdjunction.unit.app D).toHom.map W (D.isom p x) =
      (spectrification.obj D).obj.isom p
        ((spectrificationAdjunction.unit.app D).toHom.map V x) :=
  (spectrificationAdjunction.unit.app D).map_isom p x

/-- The spectrification of an `𝕃`-spectrum is the `𝕃`-spectrum. -/
theorem isIso_counit_spectrification (E : GLSpectrum 𝒰) :
    IsIso (spectrificationAdjunction.counit.app E) :=
  inferInstance

/-- The maps out of a free `𝕃`-spectrum are the maps of spectra out of its generator. -/
theorem nonempty_free_equiv (E : GSpectrumArrows 𝒰) (Z : GLSpectrum 𝒰) :
    Nonempty ((free.obj E ⟶ Z) ≃ (E ⟶ (forget 𝒰).obj Z)) :=
  ⟨freeAdjunction.homEquiv E Z⟩

/-- The `𝕃`-spectra are the algebras of the monad `𝕃`. -/
theorem nonempty_equivalence_algebra : Nonempty (GLSpectrum 𝒰 ≌ (monad 𝒰).Algebra) :=
  have := isEquivalence_toAlgebra (𝒰 := 𝒰)
  ⟨(toAlgebra 𝒰).asEquivalence⟩

end ComplementaryLemmas.SModuleSanity
