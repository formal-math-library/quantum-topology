import Canon.Bridge.Proofs.InfinityCat.LinearTransform.AdjunctionOfDualisables
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FamilyOperations
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeFacePair
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.LinearFunctorEdges
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.TransformEquivalence
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.TransposeComponents
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.UnderlyingCounit
import Canon.Lemmas.InfinityCat.Proofs.ConservativeGeneration
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FibrewiseAdjunction

/-!
# Transposes at free objects are invertible

Let `F ⊣ G` be an adjunction of linear functors between a symmetric monoidal infinity-category and
`B`, both tensored over it, with `F` dualisable at the unit, and `ν` an edge from a linear
functor to `F` followed by an integral transform, universal at the unit.  When the exchange and
projection maps are invertible, the value of `ν` at `G b` followed by the value of the transform at
the counit is invertible (Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
proof of Theorem 4.14).

## Main results

* `InfinityCat.transformFamily.isIso_transpose_freeObject`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

/-- Identified maps and edges have the same universality. -/
private theorem bijective_of_congr {D X Y : SSet.{u}} [Quasicategory D] {G : D ⟶ Y} {G₁ : D ⟶ X}
    {ρ : X ⟶ Y} (hG : G = G₁ ≫ ρ) {c c' : Y _⦋0⦌} {d : D _⦋0⦌} {e : Edge c (G.app _ d)}
    {t : X _⦋0⦌} (a : Edge c' (ρ.app _ t)) (ht : t = G₁.app _ d) (hea : e.edge = a.edge)
    {K : D _⦋0⦌}
    (hb : Function.Bijective fun z : HomotopyCategory.mk (V := (truncation 2).obj D) d ⟶
        HomotopyCategory.mk K =>
      HomotopyCategory.homMk e.toTruncated ≫ (mapHomotopyCategory ((truncation 2).map G)).map z)
    (hx : HomotopyCategory.mk t = (mapHomotopyCategory ((truncation 2).map G₁)).obj
      (HomotopyCategory.mk d)) :
    Function.Bijective fun z : HomotopyCategory.mk (V := (truncation 2).obj D) d ⟶
        HomotopyCategory.mk K =>
      HomotopyCategory.homMk a.toTruncated ≫ (mapHomotopyCategory ((truncation 2).map ρ)).map
        (eqToHom hx ≫ (mapHomotopyCategory ((truncation 2).map G₁)).map z) := by
  obtain rfl : c = c' := e.src_eq.symm.trans ((congrArg _ hea).trans a.src_eq)
  subst hG ht
  obtain rfl := Edge.ext hea
  refine (congrArg Function.Bijective (funext fun z => ?_)).mp hb
  refine congrArg (HomotopyCategory.homMk _ ≫ ·) ?_
  obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq z
  exact Eq.trans (b := (mapHomotopyCategory ((truncation 2).map ρ)).map
    ((mapHomotopyCategory ((truncation 2).map G₁)).map (HomotopyCategory.homMk e'.toTruncated)))
    rfl (congrArg (mapHomotopyCategory ((truncation 2).map ρ)).map (Category.id_comp _).symm)

/-- A family restricted to the underlying infinity-categories, followed by a functor. -/
private theorem restrict_comp {X L K N : SSet.{u}} {L₀ : L.Subcomplex} {K₀ : K.Subcomplex}
    {N₀ : N.Subcomplex} {T : L ⊗ X ⟶ K} {T₀ : (L₀ : SSet.{u}) ⊗ X ⟶ K₀} {R : K ⟶ N}
    {R₀ : (K₀ : SSet.{u}) ⟶ N₀} (hT : T₀ ≫ K₀.ι = L₀.ι ▷ X ≫ T)
    (hR : R₀ ≫ N₀.ι = K₀.ι ≫ R) : L₀.ι ▷ X ≫ T ≫ R = (T₀ ≫ R₀) ≫ N₀.ι := by
  rw [Category.assoc, hR, reassoc_of% hT]

open leftModuleOfFunctor in
/-- **Universality at an object**, for a transform with family `T₀` followed by `R₀` restricted
along a linear functor. -/
private theorem bijective_of_universal_restriction {A M B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
    {r : M ⟶ A} {qB : B ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1}
    {f : A ⟶ B} {g : A ⟶ C} {hC : C ⟶ E} {X : SSet.{u}} [Quasicategory X]
    [Quasicategory (tensoredUnderlying p (toAlgebra qC g) : SSet.{u})]
    {Φ : X ⟶ cocontinuousLinearFunctors.{w} p (toAlgebra qB f) (toAlgebra qC g)}
    {T₀ : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) ⊗ X ⟶
      tensoredUnderlying p (toAlgebra qE (g ≫ hC))}
    {R₀ : (tensoredUnderlying p (toAlgebra qE (g ≫ hC)) : SSet.{u}) ⟶
      tensoredUnderlying p (toAlgebra qC g)}
    (hΦ : (tensoredUnderlying p (toAlgebra qB f)).ι ▷ _ ≫
        MonoidalClosed.uncurry (Φ ≫ (cocontinuousLinearFunctors.{w} p (toAlgebra qB f)
          (toAlgebra qC g)).ι) = (T₀ ≫ R₀) ≫ (tensoredUnderlying p (toAlgebra qC g)).ι)
    {F : M ⟶ leftModuleOfFunctor qB f} (hF : IsLinearFunctor p r (toAlgebra qB f) F)
    {m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌}
    {x : (linearFunctorsOn p r (toAlgebra qC g) (fun _ => True) : SSet.{u}) _⦋0⦌} {d : X _⦋0⦌}
    (ν : Edge x ((linearRestriction (P := fun _ => True)
      (Q := fun H => ∃ h : IsLinearFunctor p (toAlgebra qB f) (toAlgebra qC g) H,
        SSet.PreservesSmallColimits.{w} h.underlying) hF
      fun _ _ _ => trivial).app _ (Φ.app _ d)))
    (hν : IsUniversalArrow (d := d) ((Φ ≫ linearRestriction (s := toAlgebra qC g)
        (P := fun _ => True)
        (Q := fun H => ∃ h : IsLinearFunctor p (toAlgebra qB f) (toAlgebra qC g) H,
          SSet.PreservesSmallColimits.{w} h.underlying) hF fun _ _ _ => trivial) ≫
        linearFunctorsUnderlying p r (toAlgebra qC g) (fun _ => True) ≫
        SSet.evalAt (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) m)
      (ν.map (linearFunctorsUnderlying p r (toAlgebra qC g) (fun _ => True) ≫
        SSet.evalAt (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) m)))
    {t : (tensoredUnderlying p (toAlgebra qE (g ≫ hC)) : SSet.{u}) _⦋0⦌}
    (ht : t = (lift (SSet.const (hF.underlying.app _ m)) (𝟙 X) ≫ T₀).app _ d)
    {c : (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) _⦋0⦌} (a : Edge c (R₀.app _ t))
    (hea : (ν.map (linearFunctorsUnderlying p r (toAlgebra qC g) (fun _ => True) ≫
      SSet.evalAt (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) m)).edge.1 = a.edge.1)
    (K : ((truncation 2).obj X).HomotopyCategory) :
    Function.Bijective fun z : HomotopyCategory.mk d ⟶ K =>
      HomotopyCategory.homMk a.toTruncated ≫ (mapHomotopyCategory ((truncation 2).map R₀)).map
        (eqToHom (congrArg HomotopyCategory.mk ht) ≫ (mapHomotopyCategory ((truncation 2).map
          (lift (SSet.const (hF.underlying.app _ m)) (𝟙 X) ≫ T₀))).map z) := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.mk_surjective K
  refine bijective_of_congr ?_ a ht (Subtype.ext hea) (hν.bijective_homMk K) _
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (Φ ≫ ·) (linearRestriction_evalAt hF (fun _ _ _ => trivial) m)).trans ?_
  exact (transform_evalAt hΦ _).trans (Category.assoc _ _ _).symm

/-- The map of modules of a monoidal functor, to a given composite. -/
private theorem exists_linearModuleMap {A B E : SSet.{u}} {p : A ⟶ NDelta.{u} 1}
    {qB : B ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {h : B ⟶ E} {k : A ⟶ E}
    (hk : f ≫ h = k) (hh : IsMonoidalFunctor qB qE h) (hf : IsMonoidalFunctor p qB f)
    (hp : IsCoCartesianFibration p) (hqB : IsCoCartesianFibration qB)
    (hqE : IsCoCartesianFibration qE) :
    ∃ ψ : leftModuleOfFunctor qB f ⟶ leftModuleOfFunctor qE k,
      IsLinearFunctor p (leftModuleOfFunctor.toAlgebra qB f)
        (leftModuleOfFunctor.toAlgebra qE k) ψ ∧
        ψ ≫ leftModuleOfFunctor.arrow qE k =
          leftModuleOfFunctor.arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map h := by
  subst hk
  obtain ⟨ψ, hψ, hψa⟩ := IsMonoidalFunctor.exists_moduleMap f hh
  exact ⟨ψ, IsMonoidalFunctor.isLinearFunctor_moduleMap hψ hψa hh hf hp hqB hqE, hψa⟩

open leftModuleOfFunctor in
/-- An object with a unit as marked object is the unit over `{*, 1}`. -/
private theorem nonempty_markedColours_iso_unit {𝒜 : SymmetricMonoidalInfinityCategory.{u}}
    {U : (fibre (associativeMonoidal 𝒜.proj) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶
      (deltaUnderlying 1 (associativeMonoidal 𝒜.proj) : SSet.{u})}
    {y : (fibre (associativeMonoidal 𝒜.proj) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌}
    {u₀ : (tensoredUnderlying (associativeMonoidal 𝒜.proj)
      (toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _)) : SSet.{u}) _⦋0⦌}
    (hU : IsAssociatedFunctor (associativeMonoidal 𝒜.proj)
      (NDelta.edgeOf (SimplexCategory.σ 0)) U)
    (hu : (source (associativeMonoidal 𝒜.proj) (𝟙 _)).app _ u₀.1 = (U.app _ y).1) :
    Nonempty ((markedColours (IsMonoidalFunctor.id (associativeMonoidal 𝒜.proj)).1).obj
      (HomotopyCategory.mk u₀) ≅ 𝟙_ _) := by
  have hp := isDeltaMonoidal_associativeMonoidal (hq := 𝒜.isSymmetricMonoidal) 𝒜.proj
  have := hp.isCoCartesianFibration.1
  have := quasicategory_nDelta_one.{u}
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal 𝒜.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have he : IsIso (HomotopyCategory.homMk (Edge.id (U.app _ y)).toTruncated) :=
    (HomotopyCategory.homMk_id _).symm ▸ inferInstanceAs (IsIso (𝟙 _))
  have hx : (fibreSource (IsMonoidalFunctor.id (associativeMonoidal 𝒜.proj)).1 0).app _ u₀ =
      U.app _ y := Subtype.ext hu
  exact nonempty_markedColours_obj_iso_unit _ (a₀ := U.app _ y)
    ⟨hp, U, y, Edge.id _, hU,
      (isInvertibleEdge_iff_edge _).2 ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 he)⟩
    (eqToIso (congrArg HomotopyCategory.mk hx))

namespace transformFamily

open Operators SymmetricMonoidalInfinityCategory leftModuleOfFunctor

variable {𝒜 B C E : SymmetricMonoidalInfinityCategory.{u}}
  {f : associativeMonoidalTotal 𝒜.proj ⟶ associativeMonoidalTotal B.proj}
  {g : associativeMonoidalTotal 𝒜.proj ⟶ associativeMonoidalTotal C.proj}
  {hB : associativeMonoidalTotal B.proj ⟶ associativeMonoidalTotal E.proj} {bf : B.total ⟶ E.total}
  {hC : associativeMonoidalTotal C.proj ⟶ associativeMonoidalTotal E.proj} {cf : C.total ⟶ E.total}

/-- **The transposes at the free objects are invertible.** -/
theorem isIso_transpose_freeObject
    (hf : IsMonoidalFunctor (associativeMonoidal 𝒜.proj) (associativeMonoidal B.proj) f)
    (hg : IsMonoidalFunctor (associativeMonoidal 𝒜.proj) (associativeMonoidal C.proj) g)
    (hhB : IsMonoidalFunctor (associativeMonoidal B.proj) (associativeMonoidal E.proj) hB)
    (hhC : IsMonoidalFunctor (associativeMonoidal C.proj) (associativeMonoidal E.proj) hC)
    (hbf : IsSymmetricMonoidalFunctor B E bf) (hcf : IsSymmetricMonoidalFunctor C E cf)
    (hBb : hB ≫ pullback.fst E.proj (NDelta.cut 1) = pullback.fst B.proj (NDelta.cut 1) ≫ bf)
    (hCc : hC ≫ pullback.fst E.proj (NDelta.cut 1) = pullback.fst C.proj (NDelta.cut 1) ≫ cf)
    (hfg : f ≫ hB = g ≫ hC)
    {g'} (adjg : entryColours hf.1 ⊣ g') {p'} (adjp : colourMap hcf ⊣ p')
    (hexch : ∀ w, IsIso (CategoryTheory.Adjunction.exchangeMap adjg adjp
      (eqToHom (entryColours_square hbf hcf hhB.1 hhC.1 hBb hCc hf.1 hg.1 (hg.comp_proj hhC)
        hfg rfl)) w))
    (hproj : ∀ M N, IsIso (adjp.projectionMapRight ((colourMap hbf).obj M) N))
    [hA₁ : Quasicategory (leftModuleOfFunctor (associativeMonoidal 𝒜.proj) (𝟙 _))]
    [hB₁ : Quasicategory (leftModuleOfFunctor (associativeMonoidal B.proj) f)]
    {U : (fibre (associativeMonoidal 𝒜.proj) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶
      (deltaUnderlying 1 (associativeMonoidal 𝒜.proj) : SSet.{u})}
    {y : (fibre (associativeMonoidal 𝒜.proj) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌}
    {u₀ : (tensoredUnderlying (associativeMonoidal 𝒜.proj)
      (toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _)) : SSet.{u}) _⦋0⦌}
    (hU : IsAssociatedFunctor (associativeMonoidal 𝒜.proj)
      (NDelta.edgeOf (SimplexCategory.σ 0)) U)
    (hu : (source (associativeMonoidal 𝒜.proj) (𝟙 _)).app _ u₀.1 = (U.app _ y).1)
    {F : (⟨_, hA₁⟩ : SSet.QCat.{u}) ⟶ ⟨_, hB₁⟩} {G : (⟨_, hB₁⟩ : SSet.QCat.{u}) ⟶ ⟨_, hA₁⟩}
    {adj : Adjunction F G}
    (hl : IsLinearAdjunction (associativeMonoidal 𝒜.proj) (toAlgebra _ (𝟙 _))
      (toAlgebra (associativeMonoidal B.proj) f) adj)
    {n' : Colours (isOperatorCategory_homotopyIndex B)}
    [ExactPairing ((markedColours hf.1).obj
      (HomotopyCategory.mk (hl.1.underlying.app _ u₀))) n']
    {φ : leftModuleOfFunctor (associativeMonoidal C.proj) g ⟶
      leftModuleOfFunctor (associativeMonoidal E.proj) (g ≫ hC)}
    (hφa : φ ≫ arrow (associativeMonoidal E.proj) (g ≫ hC) =
      arrow (associativeMonoidal C.proj) g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
    {hM : Quasicategory (leftModuleOfFunctor (associativeMonoidal C.proj) g)}
    {hN : Quasicategory (leftModuleOfFunctor (associativeMonoidal E.proj) (g ≫ hC))}
    {R : leftModuleOfFunctor (associativeMonoidal E.proj) (g ≫ hC) ⟶
      leftModuleOfFunctor (associativeMonoidal C.proj) g}
    {a : Adjunction (C := ⟨_, hM⟩) (D := ⟨_, hN⟩) (ObjectProperty.homMk φ)
      (ObjectProperty.homMk R)}
    (ha : IsLinearAdjunction (associativeMonoidal 𝒜.proj) (M := ⟨_, hM⟩) (N := ⟨_, hN⟩)
      (toAlgebra (associativeMonoidal C.proj) g)
      (toAlgebra (associativeMonoidal E.proj) (g ≫ hC)) a)
    {k : leftModuleOfFunctor (associativeMonoidal B.proj) f ⊗
        (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) ⟶
      transformSquares (associativeMonoidal E.proj)}
    {T : leftModuleOfFunctor (associativeMonoidal B.proj) f ⊗
        (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) ⟶
      leftModuleOfFunctor (associativeMonoidal E.proj) (g ≫ hC)}
    (hk : k ≫ transformSquares.inputs (associativeMonoidal E.proj) =
      (arrow (associativeMonoidal B.proj) f ≫ (ihom (Δ[1] : SSet.{u})).map hB) ⊗ₘ
        (deltaUnderlying 1 (associativeMonoidal E.proj)).ι)
    (hT : T ≫ toAlgebra (associativeMonoidal E.proj) (g ≫ hC) =
      fst _ _ ≫ toAlgebra (associativeMonoidal B.proj) f)
    (hTk : T ≫ pullback.snd _ _ = k ≫ transformSquares.output (associativeMonoidal E.proj))
    (hTl : ∀ K, IsLinearFunctor (associativeMonoidal 𝒜.proj)
      (toAlgebra (associativeMonoidal B.proj) f)
      (toAlgebra (associativeMonoidal E.proj) (g ≫ hC)) (lift (𝟙 _) (SSet.const K) ≫ T))
    {Φ : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} (associativeMonoidal 𝒜.proj)
        (toAlgebra (associativeMonoidal B.proj) f) (toAlgebra (associativeMonoidal C.proj) g)}
    (hΦT : MonoidalClosed.uncurry (Φ ≫ (cocontinuousLinearFunctors.{w}
        (associativeMonoidal 𝒜.proj) (toAlgebra (associativeMonoidal B.proj) f)
        (toAlgebra (associativeMonoidal C.proj) g)).ι) = T ≫ R)
    (x : (linearFunctorsOn (associativeMonoidal 𝒜.proj) (toAlgebra _ (𝟙 _))
      (toAlgebra (associativeMonoidal C.proj) g) (fun _ => True) : SSet.{u}) _⦋0⦌)
    (b₀ : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌)
    (ν : Edge x ((linearRestriction (P := fun _ => True)
      (Q := fun H => ∃ h : IsLinearFunctor (associativeMonoidal 𝒜.proj)
        (toAlgebra (associativeMonoidal B.proj) f) (toAlgebra (associativeMonoidal C.proj) g) H,
        SSet.PreservesSmallColimits.{w} h.underlying) hl.1
      fun _ _ _ => trivial).app _ (Φ.app _ b₀)))
    (hν : IsUniversalArrow (d := b₀) ((Φ ≫ linearRestriction
        (s := toAlgebra (associativeMonoidal C.proj) g) (P := fun _ => True)
        (Q := fun H => ∃ h : IsLinearFunctor (associativeMonoidal 𝒜.proj)
          (toAlgebra (associativeMonoidal B.proj) f) (toAlgebra (associativeMonoidal C.proj) g) H,
          SSet.PreservesSmallColimits.{w} h.underlying) hl.1 fun _ _ _ => trivial) ≫
        linearFunctorsUnderlying (associativeMonoidal 𝒜.proj) (toAlgebra _ (𝟙 _))
          (toAlgebra (associativeMonoidal C.proj) g) (fun _ => True) ≫
        SSet.evalAt (tensoredUnderlying (associativeMonoidal 𝒜.proj)
          (toAlgebra (associativeMonoidal C.proj) g) : SSet.{u}) u₀)
      (ν.map (linearFunctorsUnderlying (associativeMonoidal 𝒜.proj) (toAlgebra _ (𝟙 _))
          (toAlgebra (associativeMonoidal C.proj) g) (fun _ => True) ≫
        SSet.evalAt (tensoredUnderlying (associativeMonoidal 𝒜.proj)
          (toAlgebra (associativeMonoidal C.proj) g) : SSet.{u}) u₀)))
    (b : (tensoredUnderlying (associativeMonoidal 𝒜.proj)
      (toAlgebra (associativeMonoidal B.proj) f) : SSet.{u}) _⦋0⦌)
    (w : Edge
      ((linearFunctorsUnderlying (associativeMonoidal 𝒜.proj) (toAlgebra _ (𝟙 _))
          (toAlgebra (associativeMonoidal C.proj) g) (fun _ => True) ≫
        SSet.evalAt (tensoredUnderlying (associativeMonoidal 𝒜.proj)
          (toAlgebra (associativeMonoidal C.proj) g) : SSet.{u})
          (hl.2.1.underlying.app _ b)).app _
        ((linearRestriction (P := fun _ => True)
          (Q := fun H => ∃ h : IsLinearFunctor (associativeMonoidal 𝒜.proj)
            (toAlgebra (associativeMonoidal B.proj) f)
            (toAlgebra (associativeMonoidal C.proj) g) H,
            SSet.PreservesSmallColimits.{w} h.underlying) hl.1
          fun _ _ _ => trivial).app _ (Φ.app _ b₀)))
      ((cocontinuousLinearFunctorsUnderlying.{w} (associativeMonoidal 𝒜.proj)
          (toAlgebra (associativeMonoidal B.proj) f) (toAlgebra (associativeMonoidal C.proj) g) ≫
        SSet.evalAt (tensoredUnderlying (associativeMonoidal 𝒜.proj)
          (toAlgebra (associativeMonoidal C.proj) g) : SSet.{u}) b).app _ (Φ.app _ b₀)))
    (hw : w.edge.1 = ((homVertexEquiv (leftModuleOfFunctor (associativeMonoidal B.proj) f)
        (leftModuleOfFunctor (associativeMonoidal C.proj) g)).symm (Φ.app _ b₀).1).app _
        (SSet.yonedaEquiv (lift (SSet.const b.1) (𝟙 Δ[1]) ≫ adj.counit))) :
    haveI := 𝒜.isSymmetricMonoidal
    haveI := C.isSymmetricMonoidal
    haveI := (hg.isLeftTensored_module (isDeltaMonoidal_associativeMonoidal 𝒜.proj)
      (isDeltaMonoidal_associativeMonoidal C.proj)).isCoCartesianFibration.1
    haveI := quasicategory_nDelta_one.{u}
    haveI : Quasicategory (tensoredUnderlying (associativeMonoidal 𝒜.proj)
        (toAlgebra (associativeMonoidal C.proj) g) : SSet.{u}) :=
      quasicategory_fibre _ _
    IsIso (HomotopyCategory.homMk (ν.map
      (linearFunctorsUnderlying (associativeMonoidal 𝒜.proj) (toAlgebra _ (𝟙 _))
          (toAlgebra (associativeMonoidal C.proj) g) (fun _ => True) ≫
        SSet.evalAt (tensoredUnderlying (associativeMonoidal 𝒜.proj)
          (toAlgebra (associativeMonoidal C.proj) g) : SSet.{u})
          (hl.2.1.underlying.app _ b))).toTruncated ≫
      HomotopyCategory.homMk w.toTruncated) := by
  have hp := isDeltaMonoidal_associativeMonoidal (hq := 𝒜.isSymmetricMonoidal) 𝒜.proj
  have hpB := isDeltaMonoidal_associativeMonoidal (hq := B.isSymmetricMonoidal) B.proj
  have hpC := isDeltaMonoidal_associativeMonoidal (hq := C.isSymmetricMonoidal) C.proj
  have hpE := isDeltaMonoidal_associativeMonoidal (hq := E.isSymmetricMonoidal) E.proj
  have hi := IsMonoidalFunctor.id (associativeMonoidal 𝒜.proj)
  have hgE : IsMonoidalFunctor (associativeMonoidal 𝒜.proj) (associativeMonoidal E.proj)
      (g ≫ hC) := ⟨hg.comp_proj hhC, fun e he => hhC.2 _ (hg.2 e he)⟩
  have := quasicategory_nDelta_one.{u}
  have := hp.isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal 𝒜.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have := hpE.isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have := (hi.isLeftTensored_module hp hp).isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying (associativeMonoidal 𝒜.proj)
    (toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _)) : SSet.{u}) := quasicategory_fibre _ _
  have := (hf.isLeftTensored_module hp hpB).isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying (associativeMonoidal 𝒜.proj)
    (toAlgebra (associativeMonoidal B.proj) f) : SSet.{u}) := quasicategory_fibre _ _
  have := (hg.isLeftTensored_module hp hpC).isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying (associativeMonoidal 𝒜.proj)
    (toAlgebra (associativeMonoidal C.proj) g) : SSet.{u}) := quasicategory_fibre _ _
  have := (hgE.isLeftTensored_module hp hpE).isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying (associativeMonoidal 𝒜.proj)
    (toAlgebra (associativeMonoidal E.proj) (g ≫ hC)) : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨ψ, hψ, hψa⟩ := exists_linearModuleMap hfg hhB hf hp.isCoCartesianFibration
    hpB.isCoCartesianFibration hpE.isCoCartesianFibration
  obtain ⟨O⟩ := nonempty_operations hgE.1 hψ.1 hψa k hk hT hTk
  let Tx := lift (𝟙 (leftModuleOfFunctor (associativeMonoidal B.proj) f)) (SSet.const b₀) ≫ T
  have hTx : IsLinearFunctor (associativeMonoidal 𝒜.proj)
    (toAlgebra (associativeMonoidal B.proj) f)
    (toAlgebra (associativeMonoidal E.proj) (g ≫ hC)) Tx := hTl b₀
  have hR : IsLinearFunctor (associativeMonoidal 𝒜.proj)
    (toAlgebra (associativeMonoidal E.proj) (g ≫ hC))
    (toAlgebra (associativeMonoidal C.proj) g) R := ha.2.1
  -- the value of the transform at `b₀`
  have hval : (homVertexEquiv (leftModuleOfFunctor (associativeMonoidal B.proj) f)
      (leftModuleOfFunctor (associativeMonoidal C.proj) g)).symm (Φ.app _ b₀).1 = Tx ≫ R :=
    (homVertexEquiv_symm_app_eq_lift_comp_uncurry (Φ ≫ (cocontinuousLinearFunctors.{w}
      (associativeMonoidal 𝒜.proj) (toAlgebra (associativeMonoidal B.proj) f)
      (toAlgebra (associativeMonoidal C.proj) g)).ι) b₀).trans
        ((congrArg (_ ≫ ·) hΦT).trans (Category.assoc _ _ _).symm)
  -- the transformation
  obtain ⟨N, hNA, N₀, N₁', hNm⟩ := exists_transformation_linearFunctorsOn ν
  have hH : IsLinearFunctor (associativeMonoidal 𝒜.proj)
      (toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _))
      (toAlgebra (associativeMonoidal C.proj) g) (ι₀ ≫ N) :=
    N₀.symm ▸ (linearFunctorsOn_vertex x).1
  have N₁ : ι₁ ≫ N = F.hom ≫ Tx ≫ R :=
    N₁'.trans ((homVertexEquiv_symm_linearRestriction _ _ _).trans (congrArg (F.hom ≫ ·) hval))
  -- the face pair
  obtain ⟨j⟩ := nonempty_markedColours_iso_unit hU hu
  obtain ⟨y₁, ⟨FP⟩⟩ := exists_facePair_unit (v := hl.2.1.underlying.app _ b) j
  -- the counit at `b`
  have hεp : adj.counit ≫ toAlgebra (associativeMonoidal B.proj) f ≫ associativeMonoidal 𝒜.proj =
      fst _ _ ≫ toAlgebra (associativeMonoidal B.proj) f ≫ associativeMonoidal 𝒜.proj :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hl.2.2.2.1)).trans (Category.assoc _ _ _)
  obtain ⟨εb, hεb⟩ : ∃ e : Edge (hl.1.underlying.app _ (hl.2.1.underlying.app _ b)) b,
      e.edge.1 = (MapEdge.component adj.counit adj.ι₀_counit adj.ι₁_counit b.1).edge :=
    exists_componentEdge (s := NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌)
      (hl.2.1.comp hl.1).comp_base (Category.id_comp _) adj.ι₀_counit adj.ι₁_counit hεp b
  -- the components
  have hN₀ : ∀ v : (tensoredUnderlying (associativeMonoidal 𝒜.proj)
      (toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _)) : SSet.{u}) _⦋0⦌,
      ∃ e : Edge (hH.underlying.app _ v)
        (hR.underlying.app _ (hTx.underlying.app _ (hl.1.underlying.app _ v))),
        e.edge.1 = (MapEdge.component N rfl N₁ v.1).edge := fun v =>
    exists_componentEdge (s := NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌) hH.comp_base
      ((hl.1.comp (hTx.comp hR)).comp_base) rfl N₁
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hNA)).trans (Category.assoc _ _ _)) v
  obtain ⟨a₀, ha₀⟩ := hN₀ u₀
  obtain ⟨a₁, ha₁⟩ := hN₀ (hl.2.1.underlying.app _ b)
  -- the universality
  have hx₀ : hTx.underlying.app _ (hl.1.underlying.app _ u₀) =
      (lift (SSet.const (hl.1.underlying.app _ u₀)) (𝟙 _) ≫ Operations.valueMap hT).app _ b₀ :=
    Subtype.ext (congrArg (T.app _) (Prod.ext
      (congrArg Subtype.val (const_app_vertex (hl.1.underlying.app _ u₀) b₀)).symm
      (const_app_vertex b₀ (hl.1.underlying.app _ u₀).1)))
  have hΦ := (congrArg ((tensoredUnderlying (associativeMonoidal 𝒜.proj)
    (toAlgebra (associativeMonoidal B.proj) f)).ι ▷ _ ≫ ·) hΦT).trans
      (restrict_comp (T₀ := Operations.valueMap hT) (R₀ := hR.underlying) rfl rfl)
  have hη := bijective_of_universal_restriction hΦ hl.1 ν hν hx₀ a₀ ((hNm u₀).trans ha₀.symm)
  have := hexch ((markedColours hf.1).obj (HomotopyCategory.mk b) ⊗ n')
  have := hproj ((markedColours hf.1).obj (HomotopyCategory.mk b) ⊗ n')
    ((markedColours hg.1).obj (HomotopyCategory.mk (hH.underlying.app _ u₀)))
  have key := isIso_transpose_component (gE := g ≫ hC) hf hg hgE hbf hcf hhB.1 hhC.1 hBb hCc hfg
    rfl hψ hψa ha.1 hφa hR O hT hTx a.ι₀_counit a.ι₁_counit ha.2.2.2.1
    (fun t e he V => ha.bijective_counit e he V) hl.1 hH rfl N₁ hNA FP j (b := b) (n' := n')
    (HomotopyCategory.homMk εb.toTruncated) (fun V => hl.bijective_counit εb hεb V) a₀ ha₀ a₁
    ha₁ (congrArg HomotopyCategory.mk hx₀) hη adjg adjp
  refine isIso_homMk_comp_congr (a := a₁) (b := (εb.map hTx.underlying).map hR.underlying)
    (Subtype.ext (ha₁.trans (hNm _).symm)) (Subtype.ext ?_) key
  refine Eq.trans ?_ hw.symm
  exact (congrArg (fun φ : _ ⟶ leftModuleOfFunctor (associativeMonoidal C.proj) g =>
    φ.app _ εb.edge.1) hval.symm).trans (congrArg _ hεb)

end transformFamily

end InfinityCat
