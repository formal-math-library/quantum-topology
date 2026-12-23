import Canon.HigherCat.SingularCompHom
import Canon.Lemmas.CobordismGeneral.Semilinear
import Canon.Lemmas.CobordismLow.Equivariant.SingularOrbits
import Canon.Lemmas.HigherCat.EquivariantEquivalence
import Canon.Lemmas.HigherCat.ExtendedSingularFiller
import Canon.Lemmas.HigherCat.FreeEquivariantLift
import Canon.Topology.ClassifyingReduction

/-!
# Equivariant maps out of the frames of a classifying pair are homotopy fixed points

Let `χ : G → H` be a continuous homomorphism, `pr : P → X` a principal `G`-bundle and
`π : F → X` a principal `H`-bundle with a map `φ : P → F` over `X` that is equivariant along `χ`.
The equivariant maps out of the singular simplices of `F` then restrict bijectively to those out
of the singular simplices of `P`.  If `P` is weakly contractible, the latter are equivalent to
the homotopy fixed points of `G`.

## Main results

* `CobordismGeneral.StructureGroup.isIso_restrictAlong`: the restriction is an isomorphism.
* `CobordismGeneral.StructureGroup.exists_isWeakEquivalence_homotopyFixedPoints`: for a
  classifying pair, equivariant maps from the frames are equivalent to homotopy fixed points.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord

namespace CobordismGeneral.StructureGroup

variable {G H P F X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [TopologicalSpace P] [MulAction G P] [ContinuousSMul G P]
  [TopologicalSpace F] [MulAction H F] [ContinuousSMul H F]
  [TopologicalSpace X] {pr : P → X} {π : F → X}
  (χ : G →ₜ* H) (φ : C(P, F)) (hφ : ∀ (g : G) (p : P), φ (g • p) = χ g • φ p)
  (Y : SSet.{0}) [ModObj (ContinuousMap.yonedaPresheaf extSimplexTop H) Y]

include hφ in
/-- The map of singular simplices of a map that is equivariant along `χ` is semilinear along the
map of singular simplices of `χ`. -/
theorem isSemilinear_extSing_map : IsSemilinear (extSing.map (χ : C(G, H))) (extSing.map φ) :=
  fun _ _ _ => ContinuousMap.ext fun _ => hφ _ _

/-- With the action through `χ`, the identity of `Y` is semilinear along the map of singular
simplices of `χ`. -/
theorem isSemilinear_id_compHom :
    letI := extSing.compHom χ Y
    IsSemilinear (extSing.map (χ : C(G, H))) (𝟙 Y) :=
  fun _ _ _ => rfl

variable (hpr : IsPrincipalBundle G pr) (hπ : IsPrincipalBundle H π)
  (hproj : ∀ p, π (φ p) = pr p)

include hpr hπ hproj in
omit [ContinuousSMul G P] [IsTopologicalGroup G] in
/-- A singular simplex of `F` is a translate of the image of one of `P`. -/
theorem exists_smulApp_map_eq {c : SimplexCategoryᵒᵖ}
    (β : (ContinuousMap.yonedaPresheaf extSimplexTop F).obj c) :
    ∃ (h : (ContinuousMap.yonedaPresheaf extSimplexTop H).obj c)
      (p : (ContinuousMap.yonedaPresheaf extSimplexTop P).obj c),
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop H)
        (ContinuousMap.yonedaPresheaf extSimplexTop F) h ((extSing.map φ).app c p) = β := by
  let β' : C(ExtSimplex c.unop.len, F) := β
  obtain ⟨p, hp⟩ := CobordismLow.exists_extSimplex_lift
    (fun b => (hpr b).imp fun e he => he.1)
    ((⟨π, hπ.continuous⟩ : C(F, X)).comp β')
  obtain ⟨h, hh⟩ := CobordismLow.exists_continuous_smul_eq hπ (φ.comp p) β'
    fun s => (hproj (p s)).trans (hp s)
  exact ⟨h, p, ContinuousMap.ext hh⟩

include hpr hπ hproj hφ in
/-- A family of values on the simplices of `P` that is equivariant for `G` gives one value to
all the ways of writing a simplex of `F` as a translate of the image of one of `P`. -/
theorem smulApp_apply_eq_of_smulApp_map_eq {c : SimplexCategoryᵒᵖ}
    (a : (ContinuousMap.yonedaPresheaf extSimplexTop P).obj c → Y.obj c)
    (ha : ∀ (g : (ContinuousMap.yonedaPresheaf extSimplexTop G).obj c) p,
      a (smulApp (ContinuousMap.yonedaPresheaf extSimplexTop G)
          (ContinuousMap.yonedaPresheaf extSimplexTop P) g p) =
        smulApp (ContinuousMap.yonedaPresheaf extSimplexTop H) Y
          ((extSing.map (χ : C(G, H))).app c g) (a p))
    {h h' : (ContinuousMap.yonedaPresheaf extSimplexTop H).obj c}
    {p p' : (ContinuousMap.yonedaPresheaf extSimplexTop P).obj c}
    (e : smulApp (ContinuousMap.yonedaPresheaf extSimplexTop H)
        (ContinuousMap.yonedaPresheaf extSimplexTop F) h ((extSing.map φ).app c p) =
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop H)
        (ContinuousMap.yonedaPresheaf extSimplexTop F) h' ((extSing.map φ).app c p')) :
    smulApp (ContinuousMap.yonedaPresheaf extSimplexTop H) Y h (a p) =
      smulApp (ContinuousMap.yonedaPresheaf extSimplexTop H) Y h' (a p') := by
  let q : C(ExtSimplex c.unop.len, P) := p
  let q' : C(ExtSimplex c.unop.len, P) := p'
  let k : C(ExtSimplex c.unop.len, H) := h
  let k' : C(ExtSimplex c.unop.len, H) := h'
  have hs : ∀ s, k s • φ (q s) = k' s • φ (q' s) := fun s =>
    congrArg (fun f : C(ExtSimplex c.unop.len, F) => f s) e
  obtain ⟨g', hg⟩ := CobordismLow.exists_continuous_smul_eq hpr q q' fun s => by
    rw [← hproj, ← hproj, ← hπ.map_smul (k s), hs, hπ.map_smul]
  let g : (ContinuousMap.yonedaPresheaf extSimplexTop G).obj c := g'
  have hp' : p' = smulApp (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop P) g p := ContinuousMap.ext fun s => (hg s).symm
  have hk : h = mulApp (ContinuousMap.yonedaPresheaf extSimplexTop H) h'
      ((extSing.map (χ : C(G, H))).app c g) := by
    refine ContinuousMap.ext fun (s : ExtSimplex c.unop.len) => ?_
    have e' : k s • φ (q s) = (k' s * χ (g' s)) • φ (q s) := by
      exact (hs s).trans ((congrArg (fun x => k' s • φ x) (hg s).symm).trans
        ((congrArg (k' s • ·) (hφ (g' s) (q s))).trans (mul_smul _ _ _).symm))
    exact (inv_mul_eq_one.1 (hπ.eq_one_of_smul_eq
      (show ((k' s * χ (g' s))⁻¹ * k s) • φ (q s) = φ (q s) by
        rw [mul_smul, e', inv_smul_smul]))).symm
  rw [hp', ha, hk, mulApp_smulApp]

include hpr hπ hproj hφ in
/-- **Equivariant maps out of the reduced bundle.** Restriction along a map of principal bundles
over one base is an isomorphism of the simplicial sets of equivariant maps. -/
theorem isIso_restrictAlong :
    letI := extSing.compHom χ Y
    IsIso (restrictAlong (extSing.map φ) (isSemilinear_extSing_map χ φ hφ)
      (isSemilinear_id_compHom χ Y)) := by
  let := extSing.compHom χ Y
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun n => (isIso_iff_bijective _).2 ⟨fun y y' e => ?_, fun z => ?_⟩
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext β
    obtain ⟨h, p, rfl⟩ := exists_smulApp_map_eq φ hpr hπ hproj β
    refine (y.2 c b h _).trans (Eq.trans ?_ (y'.2 c b h _).symm)
    exact congrArg (smulApp _ Y h) (congrArg (fun w => w.1.app c b p) e)
  · choose h p hp using fun (c : SimplexCategoryᵒᵖ)
      (β : (ContinuousMap.yonedaPresheaf extSimplexTop F).obj c) =>
        exists_smulApp_map_eq φ hpr hπ hproj β
    have key : ∀ (c : SimplexCategoryᵒᵖ) (b : n ⟶ c)
        (k : (ContinuousMap.yonedaPresheaf extSimplexTop H).obj c) q,
        smulApp (ContinuousMap.yonedaPresheaf extSimplexTop H) Y
            (h c (smulApp _ _ k ((extSing.map φ).app c q)))
            (z.1.app c b (p c (smulApp _ _ k ((extSing.map φ).app c q)))) =
          smulApp (ContinuousMap.yonedaPresheaf extSimplexTop H) Y k (z.1.app c b q) :=
      fun c b k q => smulApp_apply_eq_of_smulApp_map_eq χ φ hφ Y hpr hπ hproj
        (z.1.app c b) (z.2 c b) (hp c _)
    refine ⟨⟨{ app := fun c b => ↾fun β => smulApp _ Y (h c β) (z.1.app c b (p c β)),
               naturality := fun {c d} θ b => ?_ }, fun c b g β => ?_⟩, ?_⟩
    · ext β
      have hn : z.1.app d (b ≫ θ)
          ((ContinuousMap.yonedaPresheaf extSimplexTop P).map θ (p c β)) =
            Y.map θ (z.1.app c b (p c β)) :=
        congrArg (fun f => f (p c β)) (z.1.naturality θ b)
      have hβ : (ContinuousMap.yonedaPresheaf extSimplexTop F).map θ β =
          smulApp (ContinuousMap.yonedaPresheaf extSimplexTop H) _
            ((ContinuousMap.yonedaPresheaf extSimplexTop H).map θ (h c β))
            ((extSing.map φ).app d
              ((ContinuousMap.yonedaPresheaf extSimplexTop P).map θ (p c β))) := by
        conv_lhs => rw [← hp c β, map_smulApp]
        rfl
      have h2 := key d (b ≫ θ) ((ContinuousMap.yonedaPresheaf extSimplexTop H).map θ (h c β))
        ((ContinuousMap.yonedaPresheaf extSimplexTop P).map θ (p c β))
      rw [← hβ, hn, ← map_smulApp] at h2
      exact h2
    · change smulApp _ Y _ _ = smulApp _ Y g (smulApp _ Y _ _)
      rw [← mulApp_smulApp, ← key c b (mulApp _ g (h c β)) (p c β), mulApp_smulApp, hp]
    · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
      ext q
      have h2 := key c b (oneApp _ c) q
      rw [oneApp_smulApp, oneApp_smulApp] at h2
      exact h2

omit [TopologicalSpace X] in
/-- The homotopy fixed points of the singular simplices of a weakly contractible space with an
action have a vertex. -/
theorem nonempty_homotopyFixedPoints_extSing (hne : Nonempty P)
    (hP : ∀ (k : ℕ) (x : P), Subsingleton (HomotopyGroup.Pi k P x)) :
    Nonempty ((homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (ContinuousMap.yonedaPresheaf extSimplexTop P)) _⦋0⦌) :=
  nonempty_equivariantHom_of_free (fun _ p => smulApp_universalSpace_injective _ p)
    (extSing.exists_boundary_filler hne hP)

/-- **Equivariant maps out of the frames of a classifying pair are homotopy fixed points**: for
a classifying pair of `χ`, the maps from the frames that are equivariant for the orthogonal
group are weakly equivalent to the homotopy fixed points of `G`, acting through `χ`. -/
theorem exists_isWeakEquivalence_homotopyFixedPoints {n : ℕ}
    (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) {E : X → Type}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
    {φ : P → (Bundle.orthonormalFrameBundle n E).TotalSpace}
    (h : Bundle.IsClassifyingReduction (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (Y : SSet.{0})
    [ModObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)) Y] :
    letI := extSing.compHom χ Y
    ∃ f : (equivariantHom
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
          (ContinuousMap.yonedaPresheaf extSimplexTop
            (Bundle.orthonormalFrameBundle n E).TotalSpace) Y).toSSet ⟶
        homotopyFixedPoints (ContinuousMap.yonedaPresheaf extSimplexTop G) Y,
      IsWeakEquivalence f := by
  let := extSing.compHom χ Y
  obtain ⟨hpr, ⟨hne, hP⟩, hcont, hproj, heq⟩ := h
  obtain ⟨u⟩ := nonempty_homotopyFixedPoints_extSing (G := G) hne hP
  have := isIso_restrictAlong χ ⟨φ, hcont⟩ heq Y hpr
    (Bundle.orthonormalFrameBundle n E).isPrincipalBundle hproj
  exact ⟨restrictAlong (extSing.map ⟨φ, hcont⟩) (isSemilinear_extSing_map χ ⟨φ, hcont⟩ heq)
      (isSemilinear_id_compHom χ Y) ≫ homotopyFixedPoints.precomp u,
    (isWeakEquivalence_of_isIso _).comp (homotopyFixedPoints.isWeakEquivalence_precomp
      (CobordismLow.smulApp_extSing_injective hpr) (extSing.exists_boundary_filler hne hP) u)⟩

end CobordismGeneral.StructureGroup
