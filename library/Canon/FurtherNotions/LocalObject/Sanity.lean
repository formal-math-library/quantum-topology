/-
Tests of fibrant replacements, homotopy function complexes and local objects.
-/
import Canon.AlgebraicTopology.SimplicialSet.Smooth.Sanity
import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.Lemmas.ComparisonTheorems.InjectiveReplacement
import Canon.Lemmas.ComparisonTheorems.LocalObject.Cospan
import Canon.Lemmas.ComparisonTheorems.LocalObject.LocalFibrant
import Canon.Lemmas.ComparisonTheorems.LocalObject.SegalMap
import Canon.Lemmas.ComparisonTheorems.LocalObject.TargetInvariance
import Canon.Lemmas.HigherCat.EmptySource
import Canon.Lemmas.SimplicialPresheaf.DiscreteSheaf
import Canon.Lemmas.SimplicialPresheaf.MappingSpaceInvariance
import Canon.Lemmas.SimplicialPresheaf.SegalLocal
import Canon.FurtherNotions.LocalObject

/-!
# Tests for local objects

* Every functor has a fibrant replacement, an isomorphism is one exactly when the functor is
  fibrant, and its values are Kan complexes, with no vertex where the functor has none.
* The homotopy function complex is a Kan complex whose vertices are the maps to the replacement. Up
  to weak equivalence it depends neither on the replacement nor on the source, and at a
  representable functor it is the value there.
* Locality can be tested on one replacement and is invariant under weak equivalences. It is computed
  for functors to sets, for `Γ`-sets, for maps of representable functors, for Segal's maps on `Δᵒᵖ`
  and for Čech nerves. The cospan of the two ends of a segment is local for every class, although it
  is not fibrant and its strict mapping spaces are too small.
* The weak equivalences and the fibrant objects of the left Bousfield localisation are those that
  the local objects give.
-/

namespace ComparisonTheorems.LocalObject

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial
open CategoryTheory.SimplicialPresheaf SSet.MappingSpace CospanExample

noncomputable section

variable {J : Type u} [SmallCategory J] {Z Z' A B : J ⥤ SSet.{u}}

/-! ### Fibrant replacements -/

/-- The identity as a fibrant replacement of a fibrant object. -/
abbrev FibrantReplacement.refl (h : injectiveFibrations J (terminal.from Z)) :
    FibrantReplacement Z where
  obj := Z
  map := 𝟙 Z
  weakEquivalence := _root_.SimplicialPresheaf.injectiveWeakEquivalences_id Z
  fibrant := h

/-- Every functor has a fibrant replacement whose map is a cofibration. -/
theorem exists_injectiveCofibrations_map (Z : J ⥤ SSet.{u}) :
    ∃ R : FibrantReplacement Z, injectiveCofibrations J R.map :=
  let ⟨R, r, hc, hr, hR⟩ := InjectiveReplacement.exists_injectiveFibrations Z
  ⟨⟨R, r, hr, hR⟩, hc⟩

/-- Every functor has a fibrant replacement. -/
theorem nonempty_fibrantReplacement (Z : J ⥤ SSet.{u}) : Nonempty (FibrantReplacement Z) :=
  (exists_injectiveCofibrations_map Z).nonempty

/-- A functor has a fibrant replacement that is an isomorphism exactly when it is fibrant. -/
theorem exists_isIso_map_iff :
    (∃ R : FibrantReplacement Z, IsIso R.map) ↔ injectiveFibrations J (terminal.from Z) := by
  refine ⟨fun ⟨R, _⟩ => ?_, fun h => ⟨.refl h, inferInstanceAs (IsIso (𝟙 Z))⟩⟩
  rw [← terminal.comp_from R.map]
  exact (injectiveCofibrations J ⊓ injectiveWeakEquivalences J).rlp.comp_mem _ _
    (_root_.SimplicialPresheaf.injectiveFibrations_of_isIso R.map) R.fibrant

/-- A fibrant replacement of a functor with an empty value has an empty value there. -/
theorem isEmpty_obj_vertices (R : FibrantReplacement Z) {j : J} (h : IsEmpty ((Z.obj j) _⦋0⦌)) :
    IsEmpty ((R.obj.obj j) _⦋0⦌) :=
  ⟨fun x => HigherCat.not_isWeakEquivalence_of_isEmpty (R.map.app j) x
    ((weakEquivalences_iff_isWeakEquivalence _).1 (R.weakEquivalence j))⟩

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- The homotopy function complexes are Kan complexes. -/
theorem kanComplex_homotopyFunctionComplex (R : FibrantReplacement Z) (A : J ⥤ SSet.{u}) :
    SSet.KanComplex ((homotopyFunctionComplex R).obj (op A)) := by
  refine (isFibrant_iff _).2 ⟨?_⟩
  rw [fibrations_eq]
  intro _ _ _ hf
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {t _} _ => ?_⟩
  -- a horn in `map(A, Z)` is a map to the replacement from the product of `A` with the horn
  let a := Functor.whiskerLeft A ((tensoringRight SSet.{u}).map Λ[n + 1, i].ι)
  have (k : J) : Mono (a.app k) := ⟨fun _ _ w => CartesianMonoidalCategory.hom_ext _ _
    (by simpa [a] using w =≫ CartesianMonoidalCategory.fst _ _)
    ((cancel_mono Λ[n + 1, i].ι).1 (by simpa [a] using w =≫ CartesianMonoidalCategory.snd _ _))⟩
  have : Mono a := NatTrans.mono_of_mono_app _
  obtain ⟨l, hl⟩ := exists_extension R.fibrant a
    (fun _ => ((weakEquivalences_iff_isWeakEquivalence _).1
      (FibrationSanity.weakEquivalences_horn_ι n i)).tensor_left _) (homEquiv t)
  exact ⟨⟨{ l := homEquiv.symm l
            fac_left := homEquiv.injective <| (homEquiv_comp _ _).trans <|
              (congrArg (a ≫ ·) (homEquiv.apply_symm_apply l)).trans hl
            fac_right := terminal.hom_ext _ _ }⟩⟩


open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- The values of a fibrant replacement are Kan complexes. -/
theorem kanComplex_obj (R : FibrantReplacement Z) (j : J) : SSet.KanComplex (R.obj.obj j) :=
  let e : R.obj.obj j ⟶ mappingSpace (discreteCoyoneda j) R.obj := inv (evalRepr j R.obj)
  have : SSet.KanComplex (mappingSpace (discreteCoyoneda j) R.obj) :=
    kanComplex_homotopyFunctionComplex R (discreteCoyoneda j)
  have : Fibration e :=
    (SSet.modelCategoryQuillen.fibration_iff e).2 (MorphismProperty.rlp_of_isIso (T := _) e)
  isFibrant_of_fibration e

/-- The cospan of the two ends of a segment is replaced by the constant cospan at the segment. -/
theorem exists_fibrantReplacement_endPoints :
    ∃ R : FibrantReplacement endPoints, R.obj = CospanExample.segment :=
  ⟨⟨_, incl, injectiveWeakEquivalences_incl, injectiveFibrations_segment⟩, rfl⟩

/-! ### Homotopy function complexes -/

/-- The vertices of the homotopy function complex `map(A, Z)` are the maps from `A` to the
replacement, and a morphism acts on them by composition. -/
theorem exists_vertexEquiv (R : FibrantReplacement Z) :
    ∃ e : ∀ A : J ⥤ SSet.{u}, (A ⟶ R.obj) ≃ ((homotopyFunctionComplex R).obj (op A)) _⦋0⦌,
      ∀ ⦃A B : J ⥤ SSet.{u}⦄ (s : A ⟶ B) (f : B ⟶ R.obj),
        ((homotopyFunctionComplex R).map s.op).app _ (e B f) = e A (s ≫ f) :=
  ⟨fun A => MappingSanity.mappingSpaceVertexEquiv A R.obj,
    fun _ _ s f => MappingSanity.mappingSpacePrecomp_vertex s f⟩

/-- The homotopy function complex does not depend on the fibrant replacement, up to natural weak
equivalence. -/
theorem exists_natTrans (R R' : FibrantReplacement Z) :
    ∃ η : homotopyFunctionComplex R ⟶ homotopyFunctionComplex R',
      ∀ A, SSet.weakEquivalences (η.app A) := by
  obtain ⟨h, -, hh⟩ :=
    exists_comparison R.weakEquivalence R'.weakEquivalence R.fibrant R'.fibrant
  exact ⟨{ app A := Export.mappingSpacePostcomp A.unop h
           naturality _ _ s := precomp_postcomp s.unop h }, fun A => hh A.unop⟩

/-- Weak equivalences `A ⟶ B` induce weak equivalences `map(B, Z) ⟶ map(A, Z)`. -/
theorem weakEquivalences_map (R : FibrantReplacement Z) {s : A ⟶ B}
    (hs : injectiveWeakEquivalences J s) :
    SSet.weakEquivalences ((homotopyFunctionComplex R).map s.op) :=
  (weakEquivalences_iff_isWeakEquivalence _).2 (isWeakEquivalence_mappingSpacePrecomp_of_app
    (fun j => (weakEquivalences_iff_isWeakEquivalence _).1 (hs j)) R.fibrant)

/-- Out of the functor represented by `j`, the homotopy function complex is `Z j` up to weak
equivalence. -/
theorem exists_weakEquivalences_representable (R : FibrantReplacement Z) (j : J) :
    ∃ f : Z.obj j ⟶ (homotopyFunctionComplex R).obj (op (discreteCoyoneda j)),
      SSet.weakEquivalences f :=
  let e : R.obj.obj j ⟶ mappingSpace (discreteCoyoneda j) R.obj := inv (evalRepr j R.obj)
  ⟨R.map.app j ≫ e, SSet.KanHomotopy.weakEquivalences_comp (R.weakEquivalence j)
    (SSet.KanHomotopy.weakEquivalences_isIso e)⟩

/-! ### Local objects -/

/-- Locality can be tested on one fibrant replacement. -/
theorem isLocalObject_iff (S : MorphismProperty (J ⥤ SSet.{u})) (R : FibrantReplacement Z) :
    IsLocalObject S Z ↔ ∀ ⦃A B : J ⥤ SSet.{u}⦄ (s : A ⟶ B), S s →
      SSet.weakEquivalences ((homotopyFunctionComplex R).map s.op) := by
  refine ⟨fun h => h R, fun h R' A B s hs => ?_⟩
  obtain ⟨g, -, hg⟩ :=
    exists_comparison R.weakEquivalence R'.weakEquivalence R.fibrant R'.fibrant
  exact (weakEquivalences_precomp_iff hg s).1 (h s hs)

/-- For a fibrant functor, locality is the condition on strict mapping spaces. -/
theorem isLocalObject_iff_of_fibrant (S : MorphismProperty (J ⥤ SSet.{u}))
    (hZ : injectiveFibrations J (terminal.from Z)) :
    IsLocalObject S Z ↔ ∀ ⦃A B : J ⥤ SSet.{u}⦄ (s : A ⟶ B), S s →
      SSet.weakEquivalences (mappingSpacePrecomp s Z) :=
  isLocalObject_iff S (.refl hZ)

/-- The `S`-local fibrant objects, which `IsLocal` defines by strict mapping spaces, are the fibrant
functors that are `S`-local. -/
theorem isLocal_iff (S : MorphismProperty (J ⥤ SSet.{u})) :
    IsLocal S Z ↔ injectiveFibrations J (terminal.from Z) ∧ IsLocalObject S Z :=
  and_congr_right fun hZ => (isLocalObject_iff_of_fibrant S hZ).symm

/-- Locality is invariant under weak equivalences. -/
theorem isLocalObject_congr (S : MorphismProperty (J ⥤ SSet.{u})) {f : Z ⟶ Z'}
    (hf : injectiveWeakEquivalences J f) : IsLocalObject S Z ↔ IsLocalObject S Z' := by
  obtain ⟨R⟩ := nonempty_fibrantReplacement Z'
  rw [isLocalObject_iff S R, isLocalObject_iff S ⟨R.obj, f ≫ R.map, fun j =>
    SSet.KanHomotopy.weakEquivalences_comp (hf j) (R.weakEquivalence j), R.fibrant⟩]
  rfl

/-- Every functor is local for a class of weak equivalences. -/
theorem isLocalObject_of_le {S : MorphismProperty (J ⥤ SSet.{u})}
    (hS : S ≤ injectiveWeakEquivalences J) (Z : J ⥤ SSet.{u}) : IsLocalObject S Z :=
  fun R _ _ s hs => weakEquivalences_map R (hS s hs)

/-- The mapping space to the terminal functor is a point. -/
def isTerminalMappingSpace (A : J ⥤ SSet.{u}) : IsTerminal (mappingSpace A (⊤_ _)) :=
  .ofUniqueHom (fun _ => homEquiv.symm (terminal.from _))
    fun _ _ => homEquiv.injective (terminal.hom_ext _ _)

/-- A functor with weakly contractible values is local for every class. -/
theorem isLocalObject_of_contractible (S : MorphismProperty (J ⥤ SSet.{u}))
    (hZ : ∀ j, SSet.weakEquivalences (SSet.stdSimplex.isTerminalObj₀.from (Z.obj j))) :
    IsLocalObject S Z := by
  have h₀ : IsIso (terminal.from (⊤_ (J ⥤ SSet.{u}))) :=
    isIso_of_isTerminal terminalIsTerminal terminalIsTerminal _
  have h : IsLocalObject S (⊤_ (J ⥤ SSet.{u})) :=
    (isLocalObject_iff_of_fibrant S (_root_.SimplicialPresheaf.injectiveFibrations_of_isIso _)).2
      fun A B s _ =>
        have : IsIso (mappingSpacePrecomp s (⊤_ (J ⥤ SSet.{u}))) :=
          isIso_of_isTerminal (isTerminalMappingSpace B) (isTerminalMappingSpace A) _
        SSet.KanHomotopy.weakEquivalences_isIso _
  refine (isLocalObject_congr S (f := terminal.from Z) fun j => ?_).2 h
  have hj : IsTerminal ((⊤_ (J ⥤ SSet.{u})).obj j) :=
    terminalIsTerminal.isTerminalObj ((evaluation J SSet.{u}).obj j) _
  rw [hj.hom_ext ((terminal.from Z).app j) (SSet.stdSimplex.isTerminalObj₀.from (Z.obj j) ≫
    (SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso hj).hom)]
  exact SSet.KanHomotopy.weakEquivalences_comp (hZ j) (SSet.KanHomotopy.weakEquivalences_isIso _)

/-- The cospan of the two ends of a segment is local for every class. It is not fibrant, so it is
not an `S`-local fibrant object for any class `S`. -/
theorem isLocalObject_endPoints (S : MorphismProperty (WalkingCospan ⥤ SSet.{0})) :
    IsLocalObject S endPoints ∧ ¬ IsLocal S endPoints :=
  ⟨(isLocalObject_congr S injectiveWeakEquivalences_incl).2
    (isLocalObject_of_contractible S fun _ => weakEquivalences_from_codisc Bool),
    fun h => not_injectiveFibrations_endPoints h.1⟩

/-- The homotopy function complex from the constant cospan at a point to the cospan of the two ends
of a segment has a vertex, although there is no map between these cospans. -/
theorem nonempty_map_point_endPoints (R : FibrantReplacement endPoints) :
    Nonempty (((homotopyFunctionComplex R).obj (op point)) _⦋0⦌) ∧
      IsEmpty ((mappingSpace point endPoints) _⦋0⦌) := by
  refine ⟨not_isEmpty_iff.1 fun _ => ?_, isEmpty_mappingSpace⟩
  refine HigherCat.not_isWeakEquivalence_of_isEmpty _ ?_
    ((weakEquivalences_iff_isWeakEquivalence _).1
      ((isLocalObject_endPoints ⊤).1 R (initial.to point) trivial))
  exact ((isTerminalMappingSpaceInitial R.obj).from Δ[0]).app _ (SSet.stdSimplex.obj₀Equiv.symm 0)

/-- A functor is local for the maps from the initial functor to the representable ones exactly when
its values are weakly contractible. -/
theorem isLocalObject_initial_iff :
    IsLocalObject (MorphismProperty.ofHoms fun j : J => initial.to (discreteCoyoneda j)) Z ↔
      ∀ j, SSet.weakEquivalences (SSet.stdSimplex.isTerminalObj₀.from (Z.obj j)) := by
  refine ⟨fun h j => ?_, isLocalObject_of_contractible _⟩
  obtain ⟨R⟩ := nonempty_fibrantReplacement Z
  have h₁ := (weakEquivalences_mappingSpacePrecomp_initial_iff j R.obj).1 (h R _ (.mk j))
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from (Z.obj j))
    (R.map.app j ≫ SSet.stdSimplex.isTerminalObj₀.from (R.obj.obj j))]
  exact SSet.KanHomotopy.weakEquivalences_comp (R.weakEquivalence j) h₁

/-- A functor is local for the map of representable functors of `f : i ⟶ j` exactly when its value
at `f` is a weak equivalence. -/
theorem isLocalObject_representable_iff {i j : J} (f : i ⟶ j) :
    IsLocalObject (MorphismProperty.ofHoms fun _ : Unit => discreteCoyonedaMap f) Z ↔
      SSet.weakEquivalences (Z.map f) := by
  obtain ⟨R⟩ := nonempty_fibrantReplacement Z
  have hR (k : J) := (weakEquivalences_iff_isWeakEquivalence _).1 (R.weakEquivalence k)
  have he (k : J) := (weakEquivalences_iff_isWeakEquivalence _).1
    (SSet.KanHomotopy.weakEquivalences_isIso (evalRepr k R.obj))
  have h : IsLocalObject (MorphismProperty.ofHoms fun _ : Unit => discreteCoyonedaMap f) Z ↔
      SSet.weakEquivalences (mappingSpacePrecomp (discreteCoyonedaMap f) R.obj) :=
    (isLocalObject_iff _ R).trans ⟨fun h => h _ (.mk ()), fun h _ _ _ ⟨_⟩ => h⟩
  rw [h, weakEquivalences_iff_isWeakEquivalence, weakEquivalences_iff_isWeakEquivalence]
  refine ⟨fun h => (hR j).of_comp_right ?_, fun h => (he j).of_comp_right ?_⟩
  · rw [R.map.naturality]
    refine (hR i).comp ((he i).of_comp_left ?_)
    rw [← evalRepr_naturality]
    exact h.comp (he j)
  · rw [evalRepr_naturality]
    refine (he i).comp ((hR i).of_comp_left ?_)
    rw [← R.map.naturality]
    exact h.comp (hR j)

/-- A functor to sets, read as a functor to discrete simplicial sets, is `S`-local exactly when
composition with every `s` in `S` is a bijection on the maps to it. -/
theorem isLocalObject_discrete_iff (S : MorphismProperty (J ⥤ SSet.{u})) (Z₀ : J ⥤ Type u) :
    IsLocalObject S (Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ) ↔
      ∀ ⦃A B : J ⥤ SSet.{u}⦄ (s : A ⟶ B), S s →
        Function.Bijective fun φ : B ⟶ Z₀ ⋙ Functor.const SimplexCategoryᵒᵖ => s ≫ φ :=
  (isLocalObject_iff_of_fibrant S (DiscretePresheaf.injectiveFibrations_disc Z₀)).trans
    (forall₄_congr fun _ _ s _ => DiscretePresheaf.weakEquivalences_mappingSpacePrecomp_iff s Z₀)

/-- A `Γ`-set is local for Segal's maps exactly when it is special: its Segal maps are bijections
and its value at `⟨0⟩` is a point. -/
theorem isLocalObject_gammaSet_iff (G : GammaObject Type) :
    IsLocalObject GammaObject.localizingMaps (G ⋙ Functor.const SimplexCategoryᵒᵖ) ↔
      (∀ k l : ℕ, Function.Bijective fun g : G.obj (FinPointed.of (k + l)) =>
        (G.map (FinPointed.collapseLeft k l) g, G.map (FinPointed.collapseRight k l) g)) ∧
        Nonempty (Unique (G.obj (FinPointed.of 0))) :=
  (isLocalObject_discrete_iff _ G).trans (DiscretePresheaf.bijective_comp_gammaLocalizingMaps_iff G)

/-- The subsets of finite sets are a `Γ`-set that is local for Segal's maps. -/
theorem isLocalObject_subsetGamma :
    IsLocalObject GammaObject.localizingMaps
      (DiscretePresheaf.subsetGamma ⋙ Functor.const SimplexCategoryᵒᵖ) :=
  (isLocalObject_gammaSet_iff _).2 ⟨DiscretePresheaf.bijective_subsetGamma_collapse,
    DiscretePresheaf.nonempty_unique_subsetGamma_zero⟩

/-- The elements of finite pointed sets are a `Γ`-set that is not local for Segal's maps. -/
theorem not_isLocalObject_pointedGamma :
    ¬ IsLocalObject GammaObject.localizingMaps
      (DiscretePresheaf.pointedGamma ⋙ Functor.const SimplexCategoryᵒᵖ) := fun h =>
  DiscretePresheaf.not_bijective_pointedGamma_collapse (((isLocalObject_gammaSet_iff _).1 h).1 1 1)

/-- Segal's maps `φ_{a,b}` of functors on `Δᵒᵖ`. -/
abbrev segalMaps : MorphismProperty (SimplexCategoryᵒᵖ ⥤ SSet.{0}) :=
  MorphismProperty.ofHoms fun p : ℕ × ℕ => deltaSegalLocalizer p.1 p.2

/-- A functor `X` on `Δᵒᵖ` is local for Segal's maps exactly when, for a fibrant replacement `RX`,
all maps `RX_{a+b} ⟶ RX_a ×_{RX_0} RX_b` are weak equivalences. -/
theorem isLocalObject_segalMaps_iff {X : SimplexCategoryᵒᵖ ⥤ SSet.{0}} (R : FibrantReplacement X) :
    IsLocalObject segalMaps X ↔ ∀ a b : ℕ, SSet.weakEquivalences (deltaSegalMap R.obj a b) :=
  (isLocalObject_iff _ R).trans
    ⟨fun h a b => (weakEquivalences_precomp_deltaSegalLocalizer_iff R.obj a b).1 (h _ (.mk (a, b))),
      fun h _ _ _ ⟨p⟩ => (weakEquivalences_precomp_deltaSegalLocalizer_iff R.obj p.1 p.2).2 (h _ _)⟩

/-- The functors on `Δᵒᵖ` that are local for Segal's maps are those with Segal's special
`Δ`-condition. -/
theorem isLocalObject_segalMaps_iff_isSegalSpecial {X : SimplexCategoryᵒᵖ ⥤ SSet.{0}} :
    IsLocalObject segalMaps X ↔ IsSegalSpecial X := by
  refine ⟨fun h => ?_, fun ⟨R, r, hr, hR, h⟩ => (isLocalObject_segalMaps_iff ⟨R, r, hr, hR⟩).2 h⟩
  obtain ⟨R⟩ := nonempty_fibrantReplacement X
  exact ⟨R.obj, R.map, R.weakEquivalence, R.fibrant, (isLocalObject_segalMaps_iff R).1 h⟩

/-- The map from the Čech nerve of a covering family to the covered object. -/
abbrev cechMap {C : Type u} [SmallCategory C] (K : Precoverage C) (p : Σ V : C, K.coverings V) :=
  Presheaf.cechNerveAugmentation fun i : p.2.1.uncurry => i.1.2

/-- A simplicial presheaf satisfies descent for a family of covers exactly when it is local for the
maps from the Čech nerves to the covered objects. -/
theorem isLocalObject_cechMap_iff {C : Type u} [SmallCategory C] (K : Precoverage C)
    (X : Cᵒᵖ ⥤ SSet.{u}) :
    IsLocalObject (MorphismProperty.ofHoms (cechMap K)) X ↔ IsInfinitySheaf K X := by
  refine ⟨fun h R r hr hR V S hS => ?_, fun h R A B s hs => ?_⟩
  · exact h ⟨R, r, hr, hR⟩ (cechMap K ⟨V, S, hS⟩) (MorphismProperty.ofHoms.mk _)
  · obtain ⟨p⟩ := hs
    exact h R.obj R.map R.weakEquivalence R.fibrant p.1 p.2.1 p.2.2

/-! ### The left Bousfield localisation -/

/-- The fibrant objects of the left Bousfield localisation at `S` are the fibrant objects that are
`S`-local. -/
theorem localFibrations_iff (S : MorphismProperty (J ⥤ SSet.{u})) :
    localFibrations S (terminal.from Z) ↔
      injectiveFibrations J (terminal.from Z) ∧ IsLocalObject S Z :=
  (isLocal_iff_localFibrations S Z).symm.trans (isLocal_iff S)

/-- The weak equivalences of the left Bousfield localisation at `S` are the maps that induce weak
equivalences of homotopy function complexes into every `S`-local object. -/
theorem localWeakEquivalences_iff (S : MorphismProperty (J ⥤ SSet.{u})) (f : A ⟶ B) :
    localWeakEquivalences S f ↔ ∀ Z : J ⥤ SSet.{u}, IsLocalObject S Z →
      ∀ R : FibrantReplacement Z, SSet.weakEquivalences ((homotopyFunctionComplex R).map f.op) :=
  ⟨fun h _ hZ R => h R.obj ⟨R.fibrant, (isLocalObject_iff_of_fibrant S R.fibrant).1
      ((isLocalObject_congr S R.weakEquivalence).1 hZ)⟩,
    fun h Z hZ => h Z ((isLocalObject_iff_of_fibrant S hZ.1).2 hZ.2) (.refl hZ.1)⟩

end

end ComparisonTheorems.LocalObject
