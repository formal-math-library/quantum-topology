import Canon.ClassicalLanglands.DModule.ExceptionalDirectImage
import Canon.LanglandsSatake.Convolution
import Canon.LanglandsSatake.SupportedSections.Sanity
import Canon.Lemmas.LanglandsSatake.Convolution.BasePointUnit
import Canon.Lemmas.LanglandsSatake.Convolution.DeltaTwistedValue
import Canon.Lemmas.LanglandsSatake.Convolution.LevelZeroProduct
import Canon.Lemmas.LanglandsSatake.Convolution.SatakeDegreeZero
import Canon.Lemmas.LanglandsSatake.Convolution.TrivialTwistedValue
import Canon.Lemmas.LanglandsSatake.Convolution.TwistedDescent
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.CentralConvolution
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.TwistedIntermediate

/-!
# Tests of the twisted exterior product and of convolution

The convolution product is `m_! (A ⊠~ B)`. For a connected reductive group the twisted exterior
product is the one module on the twisted product whose inverse image is `p^* A ⊠ B`; it is locally
an exterior product, and that of `IC_l` and `IC_m` is the intersection cohomology module of the
twisted product of the orbits. Convolution with the delta module of a loop is translation by the
loop, delta at the base point is a unit, `IC_c ⋆ IC_m` is `IC_(c + m)` when `c` is orthogonal to the
roots, and on the Satake category convolution is in degree zero. Modules of level zero and the
trivial group give further values.
-/

noncomputable section

universe w u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement DerivedCategory

namespace LanglandsSatake.ConvolutionTests

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_prod

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

section LevelZero

variable [IsAlgClosed k]

/-- With the functions at level zero the twisted exterior product is the image along the pair of
windows, which is the diagonal after the isomorphism `Γ ↦ Γ ∘ Λ₀`. -/
theorem nonempty_twistedProduct_zero_iso (b : ℕ)
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hM : IsZeroOn M ⟨(closure (ρ.loopClosedPoint b '' {g | ρ.IsBounded b g}))ᶜ,
      isClosed_closure.isOpen_compl⟩) :
    Nonempty (((twistedProduct ρ 0 b).obj M).obj (structureModule (ρ.latticeAmbient 0 k)) ≅
      (pushforwardDModule (graphPair ρ 0 b)).obj
        ((modulePullback prod.fst).obj ((modulePullback (graphLattice ρ 0 b)).obj M))) := by
  let P : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))) :=
    fun M => IsZeroOn M ⟨(closure (ρ.loopClosedPoint b '' {g | ρ.IsBounded b g}))ᶜ,
      isClosed_closure.isOpen_compl⟩
  obtain ⟨l⟩ := nonempty_graphLift_zero_iso ρ b P fun _ h => h
  let e := l.app ⟨M, hM⟩
  let x := externalProductStructureIso (graphAmbient ρ 0 b) (ρ.latticeAmbient 0 k)
    ((modulePullback (graphLattice ρ 0 b)).obj M)
  obtain ⟨d⟩ := nonempty_pairImage_zero_iso ρ b
    ((modulePullback prod.fst).obj ((modulePullback (graphLattice ρ 0 b)).obj M))
  let := HasDerivedCategory.standard (SheafOfModules.{u}
    (differentialOperatorSheaf (graphAmbient ρ 0 b ⨯ ρ.latticeAmbient 0 k)))
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k)))
  have hD : pairDescent ρ 0 b = singleFunctor _ 0 ⋙ directImage (graphPair ρ 0 b) ⋙
      homologyFunctor _ (-(jetsDimension k H (2 * 0) : ℤ)) := rfl
  have d' : (pairDescent ρ 0 b).obj ((modulePullback prod.fst).obj
      ((modulePullback (graphLattice ρ 0 b)).obj M)) ≅ (pushforwardDModule (graphPair ρ 0 b)).obj
        ((modulePullback prod.fst).obj ((modulePullback (graphLattice ρ 0 b)).obj M)) := by
    rw [hD, Functor.comp_obj, Functor.comp_obj]
    exact d
  have hT : twistedProduct ρ 0 b = graphLift ρ 0 b ⋙
      externalProduct (graphAmbient ρ 0 b) (ρ.latticeAmbient 0 k) ⋙
        (Functor.whiskeringRight _ _ _).obj (pairDescent ρ 0 b) := rfl
  rw [hT]
  simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj]
  exact ⟨(pairDescent ρ 0 b).mapIso (((externalProduct _ _).mapIso e).app _ ≪≫ x) ≪≫ d'⟩

/-- With the functions at level zero convolution is the module, in degree zero. -/
theorem nonempty_convolution_zero_iso (b : ℕ)
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hM : IsZeroOn M ⟨(closure (ρ.loopClosedPoint b '' {g | ρ.IsBounded b g}))ᶜ,
      isClosed_closure.isOpen_compl⟩) :
    letI := HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
    Nonempty (((convolution ρ 0 b).obj M).obj (structureModule (ρ.latticeAmbient 0 k)) ≅
      (singleFunctor _ 0).obj M) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k)))
  obtain ⟨e⟩ := nonempty_twistedProduct_zero_iso ρ b hM
  obtain ⟨s⟩ := nonempty_sndImage_zero_iso ρ b M
  let p : ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k ⟶ _ := prod.snd
  have hF : convolution ρ 0 b = twistedProduct ρ 0 b ⋙ (Functor.whiskeringRight _ _ _).obj
      (singleFunctor _ 0 ⋙ directImage p) := rfl
  rw [hF]
  simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj]
  exact ⟨(directImage p).mapIso ((singleFunctor _ 0).mapIso e) ≪≫ s⟩

/-- With the functions at level zero the convolution of a non-zero module is not zero. -/
theorem not_isZero_convolution_zero (b : ℕ)
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hM : IsZeroOn M ⟨(closure (ρ.loopClosedPoint b '' {g | ρ.IsBounded b g}))ᶜ,
      isClosed_closure.isOpen_compl⟩) (h : ¬ IsZero M) :
    letI := HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
    ¬ IsZero ((homologyFunctor _ 0).obj
      (((convolution ρ 0 b).obj M).obj (structureModule (ρ.latticeAmbient 0 k)))) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
  obtain ⟨e⟩ := nonempty_convolution_zero_iso ρ b hM
  exact fun hz => h (hz.of_iso ((homologyFunctor _ 0).mapIso e ≪≫
    (singleFunctorCompHomologyFunctorIso _ 0).app M).symm)

end LevelZero

section Holonomic

variable [IsAlgClosed k]

/-- Twisted products of holonomic modules are holonomic. -/
theorem isHolonomicDModule_twistedProduct (a b : ℕ)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (hA : IsHolonomicDModule A) (hB : IsHolonomicDModule B) :
    IsHolonomicDModule (((twistedProduct ρ a b).obj A).obj B) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  have := smooth_graphAmbient ρ a b
  exact (holonomicPreservation.push (pairVarietyHom ρ a b) _ (holonomicComplexes_of_module
    (isHolonomicDModule_externalProduct inferInstance (isHolonomicDModule_graphLift ρ hA) hB))).2
      (-(jetsDimension k H (2 * a) : ℤ))

/-- **The convolution product is `m_! (A ⊠~ B)`**, as in the source: the convolution map is proper
on pairs of windows, so that the direct image is the one with proper supports. -/
theorem nonempty_convolution_exceptional_iso (a b : ℕ)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (hA : IsHolonomicDModule A) (hB : IsHolonomicDModule B) :
    letI := HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
    letI := HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (pairAmbient ρ b)))
    Nonempty (((convolution ρ a b).obj A).obj B ≅
      (exceptionalDirectImage (prod.snd : pairAmbient ρ b ⟶ ρ.latticeAmbient b k)).obj
        ((singleFunctor _ 0).obj (((twistedProduct ρ a b).obj A).obj B))) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨e⟩ := nonempty_holBang_iso_holPush holonomicPreservation (pairSnd ρ b b)
  have hT := holonomicComplexes_of_module (isHolonomicDModule_twistedProduct ρ a b hA hB)
  exact ⟨((holonomicComplexes _).ι.mapIso (e.app ⟨_, hT⟩)).symm⟩

/-- The point `[g, h] = (g Λ₀, g h Λ₀)` of the pairs. -/
def pairPoint (b : ℕ) (g h : LoopGroup k H k) : (pairAmbient ρ b).left :=
  (prod.lift (ρ.loopPoint (K := k) b g) (ρ.loopPoint b (g * h))).left (IsLocalRing.closedPoint k)

omit [CharZero k] in
/-- Two points `[g, h]` agree exactly when they differ by an arc. -/
theorem pairPoint_eq_iff {a N : ℕ} {g g' h h' : LoopGroup k H k} (hg : ρ.IsBounded N g)
    (hg' : ρ.IsBounded N g') (hh : ρ.IsBounded a h) (hh' : ρ.IsBounded a h') :
    pairPoint ρ (a + N) g h = pairPoint ρ (a + N) g' h' ↔
      ∃ η : ArcGroup k H k, g' = g * ArcGroup.toLoopGroup k H k η ∧
        ρ.loopClosedPoint a h' = ρ.loopClosedPoint a (ArcGroup.toLoopGroup k H k η⁻¹ * h) := by
  have e : pairPoint ρ (a + N) g h = pairPoint ρ (a + N) g' h' ↔
      ρ.loopClosedPoint (a + N) g = ρ.loopClosedPoint (a + N) g' ∧
        ρ.loopClosedPoint (a + N) (g * h) = ρ.loopClosedPoint (a + N) (g' * h') := by
    refine ⟨fun e => ?_, fun ⟨e₁, e₂⟩ => ?_⟩
    · have e := eq_of_closedPoint_eq e
      have e₁ : ρ.loopPoint (K := k) (a + N) g = ρ.loopPoint (a + N) g' := by
        simpa only [prod.lift_fst] using congrArg (· ≫ prod.fst) e
      have e₂ : ρ.loopPoint (K := k) (a + N) (g * h) = ρ.loopPoint (a + N) (g' * h') := by
        simpa only [prod.lift_snd] using congrArg (· ≫ prod.snd) e
      exact ⟨by rw [MatrixRealisation.loopClosedPoint, e₁]; rfl,
        by rw [MatrixRealisation.loopClosedPoint, e₂]; rfl⟩
    · rw [pairPoint, pairPoint, loopPoint_eq_of_loopClosedPoint_eq ρ e₁,
        loopPoint_eq_of_loopClosedPoint_eq ρ e₂]
  rw [e]
  simp only [ρ.loopClosedPoint_eq_iff_window_eq]
  rw [← window_pair_eq_iff ρ hg hg' hh hh', forall_and, Nat.add_comm N a, window_eq_iff ρ hg hg',
    window_eq_iff ρ (hg.mono (Nat.le_add_left N a)) (hg'.mono (Nat.le_add_left N a))]

/-- **The twisted exterior product lives on the associated space** `LG ×^{L⁺G} Gr`, as in the
source. In the pairs this is the closure of the points `[g, h] = (g Λ₀, g h Λ₀)`, where `[g, h]` is
`[g', h']` exactly when `g' = g η` and `h' Λ₀ = η⁻¹ h Λ₀` for an arc `η`. -/
theorem isZeroOn_twistedProduct_and_pairPoint_eq_iff (a N : ℕ)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
    (hA : IsHolonomicDModule A)
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (hB : IsHolonomicDModule B)
    (hz : IsZeroOn B ⟨(closure (ρ.loopClosedPoint a '' {h | ρ.IsBounded a h}))ᶜ,
      isClosed_closure.isOpen_compl⟩) :
    IsZeroOn (((twistedProduct ρ a (a + N)).obj A).obj B)
        ⟨(closure {x | ∃ g h, ρ.IsBounded N g ∧ ρ.IsBounded a h ∧ pairPoint ρ (a + N) g h = x})ᶜ,
          isClosed_closure.isOpen_compl⟩ ∧
      ∀ {g g' h h'}, ρ.IsBounded N g → ρ.IsBounded N g' → ρ.IsBounded a h → ρ.IsBounded a h' →
        (pairPoint ρ (a + N) g h = pairPoint ρ (a + N) g' h' ↔
          ∃ η : ArcGroup k H k, g' = g * ArcGroup.toLoopGroup k H k η ∧
            ρ.loopClosedPoint a h' = ρ.loopClosedPoint a (ArcGroup.toLoopGroup k H k η⁻¹ * h)) := by
  refine ⟨?_, fun hg hg' hh hh' => pairPoint_eq_iff ρ hg hg' hh hh'⟩
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  have := smooth_graphAmbient ρ a (a + N)
  have hT := isHolonomicDModule_externalProduct inferInstance
    (isHolonomicDModule_graphLift ρ (a := a) (b := a + N) hA) hB
  refine (isHolonomicDModule_and_isZeroOn_of_eq_descent
    (smoothSeparated_prod (smoothSeparated_graphAmbient ρ a (a + N))
      (smoothSeparated_latticeAmbient ρ a))
    (smoothSeparated_prod (smoothSeparated_latticeAmbient ρ (a + N))
      (smoothSeparated_latticeAmbient ρ (a + N))) hT ?_ (pairDescent_eq ρ) rfl).2
  refine isZeroOn_externalProduct (graphLocus ρ a (a + N)).isClosed
    (isClosed_closure (s := ρ.loopClosedPoint a '' {h | ρ.IsBounded a h}))
    (fun V hV O hO => isZeroOn_of_isZero_restrictModules
      (isZero_restrictModules_graphLift ρ a (a + N) A) O fun p hp => Set.disjoint_left.1 hV (hO hp))
    (fun V hV O hO => hz O fun p hp => Set.disjoint_left.1 hV (hO hp)) _
    (Set.disjoint_left.2 fun p hp ⟨hpE, hpB⟩ => hp ?_)
  refine image_prod_subset (graphPair ρ a (a + N))
    (fun g : {g : LoopGroup k H k // ρ.IsBounded N g} => graphPoint ρ a N g.1 g.2)
    (fun h : {h : LoopGroup k H k // ρ.IsBounded a h} => ρ.loopPoint a h.1) isClosed_closure
    (fun g h => ?_) ((coe_graphLocus ρ a N).le hpE) ?_
  · rw [graphPoint_graphPair ρ g.2 h.2]
    exact subset_closure ⟨g.1, h.1, g.2, h.2, rfl⟩
  · rw [Set.image_eq_range] at hpB
    exact hpB

end Holonomic

section TrivialGroup

variable [IsAlgClosed k] (σ : MatrixRealisation k k)

attribute [local instance] smooth_rationalPoint

/-- For the trivial group the twisted product of the delta module with `B` is the image of `B` in
the pairs `(Λ₀, y)`. -/
theorem nonempty_twistedProduct_delta_iso (a : ℕ)
    {B : SheafOfModules.{u} (differentialOperatorSheaf (σ.latticeAmbient a k))}
    (hB : IsHolonomicDModule B) :
    Nonempty (((twistedProduct σ a (a + 1)).obj
        ((pushforwardDModule (σ.loopPoint (K := k) (a + 1) 1)).obj
          (DModule.structureSheaf
            (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj)).obj B ≅
      (pushforwardDModule (prod.lift (originMap σ _ (a + 1)) (σ.ambientInclusion a k))).obj B) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u}
    (differentialOperatorSheaf (graphAmbient σ a (a + 1) ⨯ σ.latticeAmbient a k)))
  let := HasDerivedCategory.standard (SheafOfModules.{u}
    (differentialOperatorSheaf (σ.latticeAmbient (a + 1) k ⨯ σ.latticeAmbient (a + 1) k)))
  have hT : twistedProduct σ a (a + 1) = graphLift σ a (a + 1) ⋙
      externalProduct (graphAmbient σ a (a + 1)) (σ.latticeAmbient a k) ⋙
        (Functor.whiskeringRight _ _ _).obj (pairDescent σ a (a + 1)) := rfl
  rw [hT]
  simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj]
  rw [pairDescent, Functor.comp_obj, Functor.comp_obj]
  exact nonempty_trivialTwistedValue_iso σ a hB

/-- For the trivial group the delta module is a left unit: `δ ⋆ B` is `B` in the next window. -/
theorem nonempty_convolution_delta_iso (a : ℕ)
    {B : SheafOfModules.{u} (differentialOperatorSheaf (σ.latticeAmbient a k))}
    (hB : IsHolonomicDModule B) :
    letI := HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (σ.latticeAmbient (a + 1) k)))
    Nonempty (((convolution σ a (a + 1)).obj
        ((pushforwardDModule (σ.loopPoint (K := k) (a + 1) 1)).obj
          (DModule.structureSheaf
            (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj)).obj B ≅
      (singleFunctor _ 0).obj ((pushforwardDModule (σ.ambientInclusion a k)).obj B)) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (σ.latticeAmbient (a + 1) k)))
  let := HasDerivedCategory.standard (SheafOfModules.{u}
    (differentialOperatorSheaf (σ.latticeAmbient (a + 1) k ⨯ σ.latticeAmbient (a + 1) k)))
  obtain ⟨e⟩ := nonempty_twistedProduct_delta_iso σ a hB
  let s : σ.latticeAmbient (a + 1) k ⨯ σ.latticeAmbient (a + 1) k ⟶ _ := prod.snd
  have hs : trivialPairMap σ a ≫ s = σ.ambientInclusion a k := prod.lift_snd _ _
  have := isClosedImmersion_trivialPairMap σ a
  have : IsClosedImmersion (trivialPairMap σ a ≫ s).left := by
    rw [hs]; exact σ.isClosedImmersion_ambientInclusion a k
  obtain ⟨d⟩ := nonempty_directImage_pushforward_iso (trivialPairMap σ a) s B
  have hF : convolution σ a (a + 1) = twistedProduct σ a (a + 1) ⋙
      (Functor.whiskeringRight _ _ _).obj (singleFunctor _ 0 ⋙ directImage s) := rfl
  rw [hF]
  simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj]
  exact ⟨(directImage s).mapIso ((singleFunctor _ 0).mapIso e) ≪≫ d ≪≫
    eqToIso (congrArg (fun f => (singleFunctor _ 0).obj ((pushforwardDModule f).obj B)) hs)⟩

end TrivialGroup

section Reductive

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (P : HopfAlgebra.BorelTorus k H X)

/-- The module `A` on the window of level `a + N` is holonomic and lives on the part `Gr^(N)`. -/
def IsOnPart (a N : ℕ)
    (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))) : Prop :=
  IsHolonomicDModule A ∧
    IsZeroOn A ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩

/-- The module `B` on the window of level `a` is holonomic and equivariant for the arcs. -/
def IsArcEquivariant (a : ℕ)
    (B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))) : Prop :=
  IsHolonomicDModule B ∧
    IsInvariantAlong (ρ.ambientAction a) (ρ.ambientProjection a (JetAlgebra k H (2 * a))) B

section Descent

attribute [local instance] quasiCompact_torsorProduct

/-- The inverse image along `π : E × Gr ⟶ Gr ×~ Gr`, formed as `graphLift` along `p : E ⟶ Gr`: the
lowest cohomology of `π^!` with support on the loop graphs. -/
def pairLift (a b : ℕ) :
    SheafOfModules.{u} (differentialOperatorSheaf (pairAmbient ρ b)) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (torsorProduct ρ a b)) :=
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (torsorProduct ρ a b)))
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (pairAmbient ρ b)))
  singleFunctor _ 0 ⋙ shriekPullback (graphPair ρ a b) ⋙
    derivedSupportedSections ((graphLocus ρ a b).preimage
      (prod.fst : torsorProduct ρ a b ⟶ _).left.continuous)
        (differentialOperatorSheaf (torsorProduct ρ a b)) ⋙
      homologyFunctor _ (-(jetsDimension k H (2 * a) : ℤ))

include P in
/-- **The twisted exterior product descends from the torsor**, as in the source: for a connected
reductive group the inverse image of `A ⊠~ B` along `π` is `p^* A ⊠ B`. -/
theorem nonempty_pairLift_twistedProduct_iso (hG : HopfAlgebra.IsReductive k H) (a N : ℕ)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
    (hA : IsHolonomicDModule A)
    (hz : IsZeroOn A ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩)
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (hB : IsHolonomicDModule B)
    (hinv : IsInvariantAlong (ρ.ambientAction a)
      (ρ.ambientProjection a (JetAlgebra k H (2 * a))) B) :
    Nonempty ((pairLift ρ a (a + N)).obj (((twistedProduct ρ a (a + N)).obj A).obj B) ≅
      ((externalProduct (graphAmbient ρ a (a + N)) (ρ.latticeAmbient a k)).obj
        ((graphLift ρ a (a + N)).obj A)).obj B) :=
  LanglandsSatake.nonempty_pairLift_twistedProduct_iso hG P ρ hA hz hB hinv

include P in
/-- **The twisted exterior product is the module to which `p^* A ⊠ B` descends.** For a connected
reductive group `A ⊠~ B` is the only holonomic module on the twisted product, the closure of the
image of `π`, whose inverse image along `π` is `p^* A ⊠ B`. -/
theorem nonempty_iso_twistedProduct_iff (hG : HopfAlgebra.IsReductive k H) (a N : ℕ)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
    (hA : IsHolonomicDModule A)
    (hz : IsZeroOn A ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩)
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (hB : IsHolonomicDModule B)
    (hinv : IsInvariantAlong (ρ.ambientAction a)
      (ρ.ambientProjection a (JetAlgebra k H (2 * a))) B)
    (C : SheafOfModules.{u} (differentialOperatorSheaf (pairAmbient ρ (a + N)))) :
    Nonempty (C ≅ ((twistedProduct ρ a (a + N)).obj A).obj B) ↔
      IsHolonomicDModule C ∧
      IsZeroOn C ⟨(closure ((graphPair ρ a (a + N)).left ''
        {p | (prod.fst : torsorProduct ρ a (a + N) ⟶ _).left p ∈ graphLocus ρ a (a + N)}))ᶜ,
          isClosed_closure.isOpen_compl⟩ ∧
      Nonempty ((pairLift ρ a (a + N)).obj C ≅
        ((externalProduct (graphAmbient ρ a (a + N)) (ρ.latticeAmbient a k)).obj
          ((graphLift ρ a (a + N)).obj A)).obj B) := by
  refine ⟨fun ⟨e⟩ => ?_, fun ⟨hC, hC₀, e⟩ =>
    nonempty_iso_twistedProduct_of_pairLift hG P ρ hA hz hB hinv hC hC₀ e⟩
  obtain ⟨h, h₀⟩ := isHolonomicDModule_twistedProduct_and_isZeroOn ρ (N := N) hA hB
  obtain ⟨d⟩ := nonempty_pairLift_twistedProduct_iso ρ P hG a N hA hz hB hinv
  exact ⟨IsHolonomicDModule.prop_of_iso e.symm h, h₀.of_iso e.symm,
    ⟨(pairLift ρ a (a + N)).mapIso e ≪≫ d⟩⟩

/-- The module `C` is holonomic and lives on the twisted product, the closure of the image of the
loop graphs under `π`. -/
def IsOnTwistedProduct (a b : ℕ)
    (C : SheafOfModules.{u} (differentialOperatorSheaf (pairAmbient ρ b))) : Prop :=
  IsHolonomicDModule C ∧ IsZeroOn C ⟨(closure ((graphPair ρ a b).left ''
    {p | (prod.fst : torsorProduct ρ a b ⟶ _).left p ∈ graphLocus ρ a b}))ᶜ,
      isClosed_closure.isOpen_compl⟩

include P in
/-- Among the holonomic modules on the twisted product `A ⊠~ B` is the one whose inverse image along
`π` is `p^* A ⊠ B`. -/
theorem nonempty_twistedProduct_iso_iff_pairLift (hG : HopfAlgebra.IsReductive k H) (a N : ℕ)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
    (hA : IsOnPart ρ a N A)
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (hB : IsArcEquivariant ρ a B)
    {C : SheafOfModules.{u} (differentialOperatorSheaf (pairAmbient ρ (a + N)))}
    (hC : IsOnTwistedProduct ρ a (a + N) C) :
    Nonempty (C ≅ ((twistedProduct ρ a (a + N)).obj A).obj B) ↔
      Nonempty ((pairLift ρ a (a + N)).obj C ≅
        ((externalProduct (graphAmbient ρ a (a + N)) (ρ.latticeAmbient a k)).obj
          ((graphLift ρ a (a + N)).obj A)).obj B) :=
  (nonempty_iso_twistedProduct_iff ρ P hG a N hA.1 hA.2 hB.1 hB.2 C).trans
    ⟨fun h => h.2.2, fun h => ⟨hC.1, hC.2, h⟩⟩

end Descent

/-- For a connected reductive group the convolution of two objects of the Satake category is, at
large levels, a module of the Satake category in degree zero. -/
theorem exists_convolution_iso_satakeModule (hG : HopfAlgebra.IsReductive k H)
    (A B : ρ.SatakeCategory P) :
    ∃ n₀, ∀ N, n₀ ≤ N →
      letI := HasDerivedCategory.standard
        (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (N + N) k)))
      ∃ C : ρ.SatakeModule P (N + N), Nonempty
        (((convolution ρ N (N + N)).obj (StableSystem.obj A.obj (N + N))).obj
            (StableSystem.obj B.obj N) ≅ (singleFunctor _ 0).obj C.obj) :=
  exists_forall_convolution_iso_single hG P ρ A B

attribute [local instance] smooth_rationalPoint

include P in
/-- For a connected reductive group the twisted product of the delta modules is, at every level, a
non-zero module at the pair of base points. -/
theorem exists_twistedProduct_delta_delta_iso (hG : HopfAlgebra.IsReductive k H) (a : ℕ) :
    ∃ M, ¬ IsZero M ∧ Nonempty (((twistedProduct ρ a (a + 1)).obj
        ((pushforwardDModule (ρ.loopPoint (K := k) (a + 1) 1)).obj
          (DModule.structureSheaf
            (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj)).obj
        ((pushforwardDModule (ρ.loopPoint (K := k) a 1)).obj
          (DModule.structureSheaf
            (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj) ≅
      (pushforwardDModule (prod.lift (ρ.loopPoint (K := k) (a + 1) 1)
        (ρ.loopPoint (a + 1) 1))).obj M) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u}
    (differentialOperatorSheaf (graphAmbient ρ a (a + 1) ⨯ ρ.latticeAmbient a k)))
  let := HasDerivedCategory.standard (SheafOfModules.{u}
    (differentialOperatorSheaf (ρ.latticeAmbient (a + 1) k ⨯ ρ.latticeAmbient (a + 1) k)))
  have := isIso_rationalPoint_hom (k := k)
  have hT : twistedProduct ρ a (a + 1) = graphLift ρ a (a + 1) ⋙
      externalProduct (graphAmbient ρ a (a + 1)) (ρ.latticeAmbient a k) ⋙
        (Functor.whiskeringRight _ _ _).obj (pairDescent ρ a (a + 1)) := rfl
  rw [hT]
  simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj]
  rw [pairDescent, Functor.comp_obj, Functor.comp_obj]
  exact nonempty_deltaTwistedValue_iso ρ hG P a

include P in
/-- For a connected reductive group the convolution of the delta modules is, at every level, a
non-zero module at the base point, in degree zero. -/
theorem exists_convolution_delta_delta_iso (hG : HopfAlgebra.IsReductive k H) (a : ℕ) :
    letI := HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + 1) k)))
    ∃ M, ¬ IsZero M ∧ Nonempty (((convolution ρ a (a + 1)).obj
        ((pushforwardDModule (ρ.loopPoint (K := k) (a + 1) 1)).obj
          (DModule.structureSheaf
            (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj)).obj
        ((pushforwardDModule (ρ.loopPoint (K := k) a 1)).obj
          (DModule.structureSheaf
            (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj) ≅
      (singleFunctor _ 0).obj ((pushforwardDModule (ρ.loopPoint (K := k) (a + 1) 1)).obj M)) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + 1) k)))
  let := HasDerivedCategory.standard (SheafOfModules.{u}
    (differentialOperatorSheaf (ρ.latticeAmbient (a + 1) k ⨯ ρ.latticeAmbient (a + 1) k)))
  obtain ⟨M, hM, ⟨e⟩⟩ := exists_twistedProduct_delta_delta_iso ρ P hG a
  let p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶
      ρ.latticeAmbient (a + 1) k := ρ.loopPoint (K := k) (a + 1) 1
  let s : ρ.latticeAmbient (a + 1) k ⨯ ρ.latticeAmbient (a + 1) k ⟶ _ := prod.snd
  have hs : prod.lift p p ≫ s = p := prod.lift_snd _ _
  have := isClosedImmersion_basePointPair ρ (a + 1)
  have : IsClosedImmersion (prod.lift p p ≫ s).left := by
    rw [hs]; exact isClosedImmersion_loopPoint_one ρ (a + 1)
  obtain ⟨d⟩ := nonempty_directImage_pushforward_iso (prod.lift p p) s M
  have hF : convolution ρ a (a + 1) = twistedProduct ρ a (a + 1) ⋙
      (Functor.whiskeringRight _ _ _).obj (singleFunctor _ 0 ⋙ directImage s) := rfl
  rw [hF]
  simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj]
  exact ⟨M, hM, ⟨(directImage s).mapIso ((singleFunctor _ 0).mapIso e) ≪≫ d ≪≫
    eqToIso (congrArg (fun f => (singleFunctor _ 0).obj ((pushforwardDModule f).obj M)) hs)⟩⟩

include P in
/-- For a connected reductive group the twisted product of a module of level `N` with delta is, at
every level, its image on the diagonal of the pairs. -/
theorem nonempty_twistedProduct_delta_right_iso (hG : HopfAlgebra.IsReductive k H) (a N : ℕ)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
    (hA : IsHolonomicDModule A)
    (hz : IsZeroOn A ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩) :
    Nonempty (((twistedProduct ρ a (a + N)).obj A).obj (basePointModule ρ a) ≅
      (pushforwardDModule (windowDiagonal ρ (a + N))).obj A) :=
  nonempty_twistedProduct_basePoint_iso ρ hG P ⟨hA, hz⟩

include P in
/-- For a connected reductive group delta is a right unit of convolution at every level: `A ⋆ δ`
is `A`, in degree zero. -/
theorem nonempty_convolution_delta_right_iso (hG : HopfAlgebra.IsReductive k H) (a N : ℕ)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
    (hA : IsHolonomicDModule A)
    (hz : IsZeroOn A ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩) :
    letI := HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k)))
    Nonempty (((convolution ρ a (a + N)).obj A).obj (basePointModule ρ a) ≅
      (singleFunctor _ 0).obj A) :=
  nonempty_convolution_basePoint_iso ρ hG P ⟨hA, hz⟩

include P in
/-- The twisted exterior product is locally an exterior product: round `g Λ₀` the pairs are a
product of an open `U` of the window with the second window, `(y Λ₀, h Λ₀)` standing for the pair of
`y Λ₀` and `y h Λ₀`, and there `A ⊠~ B` is the exterior product of `A` and `B`. -/
theorem exists_chart_twistedProduct_iso (hG : HopfAlgebra.IsReductive k H) (a : ℕ) {N : ℕ}
    {g : LoopGroup k H k} (hg : ρ.IsBounded N g) :
    ∃ (U : Over (Spec (CommRingCat.of k))) (_ : Smooth U.hom)
      (u : U ⟶ ρ.latticeAmbient (a + N) k) (_ : IsOpenImmersion u.left)
      (e : ρ.latticeAmbient a k ⟶ ρ.latticeAmbient (a + N) k) (_ : IsClosedImmersion e.left)
      (j : U ⨯ ρ.latticeAmbient (a + N) k ⟶ pairAmbient ρ (a + N)) (_ : IsOpenImmersion j.left),
      ρ.loopClosedPoint (a + N) g ∈ Set.range u.left ∧
      (∀ p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ U,
        (p ≫ u).left (IsLocalRing.closedPoint k) ∈
          closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}) →
        ∃ y, ρ.IsBounded N y ∧ p ≫ u = ρ.loopPoint (a + N) y ∧ ∀ h, ρ.IsBounded a h →
          prod.lift p (ρ.loopPoint a h ≫ e) ≫ j =
            prod.lift (ρ.loopPoint (a + N) y) (ρ.loopPoint (a + N) (y * h))) ∧
      ∀ (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k)))
        (B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))),
        IsHolonomicDModule A →
        IsZeroOn A ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
          isClosed_closure.isOpen_compl⟩ →
        IsHolonomicDModule B →
        IsInvariantAlong (ρ.ambientAction a) (ρ.ambientProjection a (JetAlgebra k H (2 * a))) B →
        Nonempty ((restrictDModules j).obj (((twistedProduct ρ a (a + N)).obj A).obj B) ≅
          ((externalProduct U (ρ.latticeAmbient (a + N) k)).obj ((restrictDModules u).obj A)).obj
            ((pushforwardDModule e).obj B)) := by
  obtain ⟨U, hU, u, hu, e, he, j, hj, hgu, -, -, hp, hAB⟩ :=
    SatakeTheory.exists_chart_twistedProduct_iso hG P ρ a hg
  exact ⟨U, hU, u, hu, e, he, j, hj, hgu, hp, hAB⟩

/-- A *chart* of the pairs: the product of an open `U` of the window with the second window, open in
the pairs, in which the point `(y Λ₀, h Λ₀)` is the pair of `y Λ₀` and `y h Λ₀`. -/
structure PairChart (a N : ℕ) where
  /-- The open `U`. -/
  {U : Over (Spec (CommRingCat.of k))}
  /-- It is smooth. -/
  smooth : Smooth U.hom
  /-- Its inclusion in the window. -/
  u : U ⟶ ρ.latticeAmbient (a + N) k
  /-- It is open there. -/
  isOpenImmersion_u : IsOpenImmersion u.left
  /-- The inclusion of the smaller window. -/
  e : ρ.latticeAmbient a k ⟶ ρ.latticeAmbient (a + N) k
  /-- It is closed. -/
  isClosedImmersion_e : IsClosedImmersion e.left
  /-- The inclusion of the product in the pairs. -/
  j : U ⨯ ρ.latticeAmbient (a + N) k ⟶ pairAmbient ρ (a + N)
  /-- It is open. -/
  isOpenImmersion_j : IsOpenImmersion j.left
  /-- The product takes `(y Λ₀, h Λ₀)` to `(y Λ₀, y h Λ₀)`. -/
  lift_comp : ∀ p : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶ U,
    (p ≫ u).left (IsLocalRing.closedPoint k) ∈
      closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}) →
    ∃ y, ρ.IsBounded N y ∧ p ≫ u = ρ.loopPoint (a + N) y ∧ ∀ h, ρ.IsBounded a h →
      prod.lift p (ρ.loopPoint a h ≫ e) ≫ j =
        prod.lift (ρ.loopPoint (a + N) y) (ρ.loopPoint (a + N) (y * h))

attribute [local instance] PairChart.smooth PairChart.isOpenImmersion_u PairChart.isOpenImmersion_j
  PairChart.isClosedImmersion_e

include P in
/-- Round each `g Λ₀` there is a chart in which `A ⊠~ B` is the exterior product of `A` and `B`. -/
theorem exists_pairChart_twistedProduct_iso (hG : HopfAlgebra.IsReductive k H) (a : ℕ) {N : ℕ}
    {g : LoopGroup k H k} (hg : ρ.IsBounded N g) :
    ∃ c : PairChart ρ a N, ρ.loopClosedPoint (a + N) g ∈ Set.range c.u.left ∧
      ∀ A B, IsOnPart ρ a N A → IsArcEquivariant ρ a B →
        Nonempty ((restrictDModules c.j).obj (((twistedProduct ρ a (a + N)).obj A).obj B) ≅
          ((externalProduct c.U _).obj ((restrictDModules c.u).obj A)).obj
            ((pushforwardDModule c.e).obj B)) := by
  obtain ⟨U, hU, u, hu, e, he, j, hj, hgu, hp, hAB⟩ :=
    exists_chart_twistedProduct_iso ρ P hG a hg
  exact ⟨⟨hU, u, hu, e, he, j, hj, hp⟩, hgu, fun A B hA hB => hAB A B hA.1 hA.2 hB.1 hB.2⟩

/-- The set `S` is the twisted product of the orbits of `l` and `m`: it is locally closed and
irreducible, and its closed points are the pairs `(g Λ₀, g h Λ₀)` with `g` in the orbit of `l` and
`h` in that of `m`. -/
def IsTwistedOrbit (b : ℕ) (l m : X →+ ℤ) (S : Set (pairAmbient ρ b).left) : Prop :=
  IsLocallyClosed S ∧ IsIrreducible S ∧
    ∀ x, x ∈ S ∩ closedPoints _ ↔ ∃ g h : LoopGroup k H k,
      (ρ.IsBounded b g ∧ ρ.IsBounded b (g * h) ∧
        loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l ∧
        loopQuotientPoint k H (CommAlgCat.of k k) h ∈ P.arcOrbit m) ∧
      (prod.lift (ρ.loopPoint b g) (ρ.loopPoint b (g * h))).left (IsLocalRing.closedPoint k) = x

/-- For a connected reductive group the twisted product of `IC_l` and `IC_m` is the intermediate
extension of the structure sheaf of the twisted product of the orbits, the irreducible set whose
closed points are the pairs `(g Λ₀, g h Λ₀)` with `g` in the orbit of `l` and `h` in that of `m`. -/
theorem exists_isIntermediateExtensionOfStructure_twistedProduct
    (hG : HopfAlgebra.IsReductive k H) {a N : ℕ} {l m : X →+ ℤ} (hl : P.IsDominant l)
    (hm : P.IsDominant m) (hb : ρ.IsBounded N (P.loopPoint l))
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
    (hA : ρ.IsIntersectionCohomology P (a + N) l A)
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (hB : ρ.IsIntersectionCohomology P a m B) :
    ∃ S : Set (pairAmbient ρ (a + N)).left, IsLocallyClosed S ∧ IsIrreducible S ∧
      (∀ x, x ∈ S ∩ closedPoints _ ↔ ∃ g h : LoopGroup k H k,
        (ρ.IsBounded (a + N) g ∧ ρ.IsBounded (a + N) (g * h) ∧
          loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l ∧
          loopQuotientPoint k H (CommAlgCat.of k k) h ∈ P.arcOrbit m) ∧
        (prod.lift (ρ.loopPoint (a + N) g) (ρ.loopPoint (a + N) (g * h))).left
          (IsLocalRing.closedPoint k) = x) ∧
      IsIntermediateExtensionOfStructure (pairAmbient ρ (a + N)) S
        (((twistedProduct ρ a (a + N)).obj A).obj B) := by
  obtain ⟨S, hS, hi, hSc, h⟩ :=
    SatakeTheory.exists_isIntermediateExtensionOfStructure_twistedProduct hG hl hm hb hA hB
  exact ⟨S, hS, hi, fun x => (Set.ext_iff.1 hSc x).trans Prod.exists, h⟩

/-- The twisted product of `IC_l` and `IC_m` is the intermediate extension of the structure sheaf of
the twisted product of the orbits. -/
theorem exists_isTwistedOrbit_isIntermediateExtensionOfStructure
    (hG : HopfAlgebra.IsReductive k H) {a N : ℕ} {l m : X →+ ℤ} (hl : P.IsDominant l)
    (hm : P.IsDominant m) (hb : ρ.IsBounded N (P.loopPoint l))
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
    (hA : ρ.IsIntersectionCohomology P (a + N) l A)
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (hB : ρ.IsIntersectionCohomology P a m B) :
    ∃ S, IsTwistedOrbit ρ P (a + N) l m S ∧
      IsIntermediateExtensionOfStructure _ S (((twistedProduct ρ a (a + N)).obj A).obj B) := by
  obtain ⟨S, hS, hi, hSc, h⟩ :=
    exists_isIntermediateExtensionOfStructure_twistedProduct ρ P hG hl hm hb hA hB
  exact ⟨S, ⟨hS, hi, hSc⟩, h⟩

include P in
/-- For a connected reductive group convolution with the delta module at the lattice of a loop `g`
is the translation by `g`, which takes `h Λ₀` to `g h Λ₀`. -/
theorem exists_translation_convolution_iso (hG : HopfAlgebra.IsReductive k H) (a : ℕ) {N : ℕ}
    {g : LoopGroup k H k} (hg : ρ.IsBounded N g)
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (hB : IsHolonomicDModule B)
    (hinv : IsInvariantAlong (ρ.ambientAction a)
      (ρ.ambientProjection a (JetAlgebra k H (2 * a))) B) :
    letI := HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k)))
    ∃ τ : ρ.latticeAmbient a k ⟶ ρ.latticeAmbient (a + N) k,
      (∀ h : LoopGroup k H k, ρ.IsBounded a h →
        ρ.loopPoint (K := k) a h ≫ τ = ρ.loopPoint (a + N) (g * h)) ∧
      Nonempty (((convolution ρ a (a + N)).obj
          ((pushforwardDModule (ρ.loopPoint (K := k) (a + N) g)).obj
            (DModule.structureSheaf
              (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj)).obj B ≅
        (singleFunctor _ 0).obj ((pushforwardDModule τ).obj B)) :=
  ⟨SatakeTheory.loopTranslation ρ a hg, fun _ => SatakeTheory.loopPoint_loopTranslation ρ a hg,
    SatakeTheory.nonempty_convolution_loopPointModule_iso hG P ρ a hg hB hinv⟩

/-- For a connected reductive group `IC_c ⋆ IC_m` is `IC_(c + m)`, in degree zero, when `c` is
orthogonal to the roots. For a torus these are all convolutions of simple modules. -/
theorem exists_convolution_intersectionCohomology_iso (hG : HopfAlgebra.IsReductive k H) {a N : ℕ}
    {c m : X →+ ℤ} (hc : ∀ α ∈ P.positiveRoots, c α = 0) (hb : ρ.IsBounded N (P.loopPoint c))
    (hm : P.IsDominant m)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
    (hA : ρ.IsIntersectionCohomology P (a + N) c A)
    {B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
    (hB : ρ.IsIntersectionCohomology P a m B) :
    letI := HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k)))
    ∃ C, ρ.IsIntersectionCohomology P (a + N) (c + m) C ∧
      Nonempty (((convolution ρ a (a + N)).obj A).obj B ≅ (singleFunctor _ 0).obj C) :=
  SatakeTheory.exists_convolution_central_iso hG hc hb hm hA hB

end Reductive

/-- Between levels `a > b` the twisted exterior product is zero. -/
theorem isZero_twistedProduct_of_lt {a b : ℕ} (h : b < a)
    (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
    (B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))) :
    IsZero (((twistedProduct ρ a b).obj A).obj B) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a b)))
  have hz : IsZero ((graphLift ρ a b).obj A) := by
    refine (DerivedCategory.homologyFunctor _ _).map_isZero ?_
    change IsZero ((derivedSupportedSections (graphLocus ρ a b) _).obj _)
    rw [graphLocus, dif_neg (not_le.2 h)]
    exact SupportedSectionsSanity.isZero_derivedSupportedSections_bot _
  exact (pairDescent ρ a b).map_isZero
    (((externalProduct _ _).flip.obj B).map_isZero hz)

end LanglandsSatake.ConvolutionTests

end
