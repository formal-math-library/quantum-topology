/-
The knot complexes of the diagram of a knot in a winding frame.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.Flavours.GenericPair
import Canon.Lemmas.FloerAnalysis.SURG.AlexanderShift
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.KnotHooks
import Canon.Lemmas.FloerAnalysis.SURG.WindingGrading

/-!
# The knot complexes of a winding frame

In a frame of a knot the lower circles, the cores and the two basepoints form a doubly pointed
diagram of the knot, the pair `(0, 2)` of every winding triple.  If no holomorphic sphere that is
not constant meets its generators, any analytic data make it a diagram of the three-sphere with
analytic data.  So what is known of the knot complexes of all such diagrams near the complex
structure holds at paths that have, besides, any property generic for the data of the pair; and
their Alexander gradings are the level `coreGrading` plus one constant, independent of the turns,
the data and the path.

## Main results

* `FloerAnalysis.exists_path_of_sphereDiagram`: the diagrams of the sphere from data.
* `FloerAnalysis.Surgery.WindingFrame.odd_card_generator_core`: oddly many generators.
* `FloerAnalysis.Surgery.WindingFrame.exists_shift_knotComplex`: the knot complexes.
-/

open Set Filter Function Module HeegaardFloer Manifold3
open scoped Manifold ContDiff Topology

open Metric (sphere)

noncomputable section

namespace FloerAnalysis

/-- A property that holds for a generic path of a diagram holds for one as near to the complex
structure as desired, that is a path of the data. -/
theorem FlavourLevels.exists_path_mem_nhds {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (E : AnalyticDiagram o) {P : E.StructurePath → Prop}
    (hP : E.HoldsForGenericPath P)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) E.SymProduct)}
    (hO : O ∈ 𝓝 (complexStructurePath E.SymProduct)) :
    ∃ J ∈ O, IsNearlySymmetricPathFor SymmetricProductSpace.mk E.nearDiagonal E.metric J ∧ P J := by
  obtain ⟨U, -, hU, G, -, hGd, hGP⟩ := hP
  obtain ⟨K, hKd, -⟩ := E.exists_isNearlySymmetric
  have hJ := ComplexStructurePath.isNearlySymmetricPathFor_smul_I
    (S := E.Surface) hKd.2.2.2.1 E.metric
  have h0 : complexStructurePath E.SymProduct ∈ nearlySymmetricPaths SymmetricProductSpace.mk
      E.nearDiagonal E.metric ({F | IsNearlySymmetric (range ∘ E.lower) (range ∘ E.upper) E.marked
        E.nearDiagonal E.metric F} ∩ U) :=
    ⟨hJ, fun _ _ => ⟨⟨hKd, hJ⟩, hU⟩⟩
  obtain ⟨J, hJO, hJG⟩ := mem_closure_iff_nhds.1 (hGd ⟨_, h0⟩) (Subtype.val ⁻¹' O)
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hO)
  exact ⟨J.1, hJO, J.2.1, hGP J hJG⟩

/-- Data of a doubly pointed diagram of a knot in the three-sphere with as many circles as its
genus make it a diagram with analytic data, if no holomorphic sphere that is not constant meets
its generators: so near the complex structure some path has a given generic property and the
properties that are generic for all diagrams of the knot. -/
theorem exists_path_of_sphereDiagram {S : Type} [hT : TopologicalSpace S]
    [hC : ChartedSpace ℂ S] [hR : RiemannSurface S] [hN : Nonempty S] {d : ℕ}
    {lower upper : Fin d → Circle → S} {w z : S} {K : Knot.Link (𝓡 3)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : ∃ (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (ι : S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) d 1 H₁ H₂
          (fun i : Fin (d + 1 - 1) => ι ∘ lower i) (fun i : Fin (d + 1 - 1) => ι ∘ upper i)
          (fun _ => ι w) ι ∧
        IsKnotDiagram d 1 H₁ H₂ (fun i : Fin (d + 1 - 1) => ι ∘ lower i)
          (fun i : Fin (d + 1 - 1) => ι ∘ upper i) (fun _ => ι w) (fun _ => ι z) K)
    (hs : ∀ u v : ℂ → SymmetricProductSpace S d,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v →
      (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
      u 0 ∈ torus (range ∘ lower) ∩ torus (range ∘ upper) → ∀ z, u z = u 0)
    {R : ℤ → ℕ}
    (hhook : ∀ (D : MinusLaws.SphereDiagram) (z : D.Surface), 0 < D.genus →
      MinusLaws.IsDiagramOfKnot D z K → D.HoldsForGenericPath fun J =>
        (∃ C : KnotFloer.KnotComplex D.Generator,
          C.differential = MinusLaws.knotDifferential D J ∧
          MinusLaws.IsKnotGrading D z J C.maslov (fun x _ => (C.alexander x : ℚ))) ∧
        ∀ C : KnotFloer.KnotComplex D.Generator, C.differential = MinusLaws.knotDifferential D J →
          MinusLaws.IsKnotGrading D z J C.maslov (fun x _ => (C.alexander x : ℚ)) →
          ∀ s, finrank (ZMod 2) (hatSurgeryHomology C s) = R s)
    {B : Set S} {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {hex : ∃ J, IsNearlySymmetric (range ∘ lower) (range ∘ upper) B V g J}
    (hmeet : MeetsEveryRegion (range ∘ lower) (range ∘ upper) B)
    (hdis : Disjoint (closure V) (torus (range ∘ lower) ∪ torus (range ∘ upper)))
    (hw : w ∈ B) (hd : 0 < d)
    {P : (ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}
    (hP : HeegaardFloer.HoldsForGenericPath hex P)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (hO : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d))) :
    ∃ J ∈ O, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J ∧ P J ∧
      ∃ C : KnotFloer.KnotComplex ↥(torus (range ∘ lower) ∩ torus (range ∘ upper)),
        C.differential =
            minusDifferential (range ∘ lower) (range ∘ upper) (fun _ : Fin 1 => w) J ∧
          IsGrading (range ∘ lower) (range ∘ upper) (fun _ : Fin 1 => w) (fun _ : Fin 1 => z) J id
            C.maslov (fun x _ => (C.alexander x : ℚ)) ∧
          ∀ s, finrank (ZMod 2) (hatSurgeryHomology C s) = R s := by
  obtain ⟨H₁, H₂, ι, hc, hkd⟩ := hK
  let D : MinusLaws.SphereDiagram :=
    { genus := d
      lowerBody := H₁
      upperBody := H₂
      Surface := S
      topology := hT
      chartedSpace := hC
      riemannSurface := hR
      nonemptySurface := hN
      inclusion := ι
      lower := lower
      upper := upper
      basepoint := w
      isDiagram := hc
      sphere_eq_const := hs
      marked := B
      nearDiagonal := V
      metric := g
      exists_isNearlySymmetric := hex
      meetsEveryRegion := hmeet
      basepoint_mem_marked := hw
      disjoint_closure := hdis }
  have hP' : D.HoldsForGenericPath P := by
    refine ⟨univ, isOpen_univ, mem_univ _, ?_⟩
    rw [inter_univ]
    exact hP
  obtain ⟨J, hJO, hJ, hPJ, ⟨C, hC', hgr⟩, hR'⟩ := FlavourLevels.exists_path_mem_nhds D
    (FlavourLevels.holdsForGenericPath_and D hP' (hhook D z hd hkd)) hO
  exact ⟨J, hJO, hJ, hPJ, C, hC', hgr, hR' C hC' hgr⟩

namespace Surgery.WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

variable (hK : ∀ a b, ((F.tripleW a b).pair 0 2 (by decide)).IsKnotDiagramOf
  (Manifold.sphereOrientation 3) (fun _ => F.zPoint) K)

include hK in
/-- The knot's diagram of a frame is valid. -/
theorem isValid_knotDiagram (a b : ℕ) :
    DoublyPointed.IsValid ⟨(F.tripleW a b).pair 0 2 (by decide), (0 : Fin 1), rfl, F.zPoint⟩ :=
  MinusLaws.isValid_of_isDoublyPointedDiagramOf
    (P := ⟨(F.tripleW a b).pair 0 2 (by decide), (0 : Fin 1), rfl, F.zPoint⟩) (K := K) (hK a b)

include hK in
/-- The knot's diagram of a frame has an odd number of generators, given invariance along moves
and moves connecting diagrams. -/
theorem odd_card_generator_core (I : BP.MoveInputs)
    (hjoin : ∀ D D' : PointedDiagram, D.k = 1 → D'.k = 1 →
      D.IsDiagramOf (Manifold.sphereOrientation 3) → D'.IsDiagramOf (Manifold.sphereOrientation 3) →
      D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves ∅ D' ∅) :
    Odd (Nat.card ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) := by
  let P := (F.tripleW 0 0).pair 0 2 (by decide)
  have hdo : P.IsDiagramOf (Manifold.sphereOrientation 3) :=
    let ⟨H₁, H₂, ι, hc, _⟩ := hK 0 0
    ⟨H₁, H₂, ι, hc⟩
  have hA : P.IsAdmissible :=
    (Diag.isRigid_of_isKnotDiagramOf_sphere K P (fun _ => F.zPoint) (hK 0 0)).isAdmissible
  have hodd : Odd (Nat.card P.Generator) :=
    (isHatRank_sphere I _ hjoin).odd_card_generator (D := P) odd_one I rfl hdo hA
      (Diag.nonempty_analyticData P).some
  exact hodd

variable (hs : ∀ u v : ℂ → SymmetricProductSpace S d,
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v →
    (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
    u 0 ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.core) → ∀ z, u z = u 0)
  {R : ℤ → ℕ}
  (hhook : ∀ (D : MinusLaws.SphereDiagram) (z : D.Surface), 0 < D.genus →
    MinusLaws.IsDiagramOfKnot D z K → D.HoldsForGenericPath fun J =>
      (∃ C : KnotFloer.KnotComplex D.Generator, C.differential = MinusLaws.knotDifferential D J ∧
        MinusLaws.IsKnotGrading D z J C.maslov (fun x _ => (C.alexander x : ℚ))) ∧
      ∀ C : KnotFloer.KnotComplex D.Generator, C.differential = MinusLaws.knotDifferential D J →
        MinusLaws.IsKnotGrading D z J C.maslov (fun x _ => (C.alexander x : ℚ)) →
        ∀ s, finrank (ZMod 2) (hatSurgeryHomology C s) = R s)

include hK hs hhook in
/-- Near the complex structure some path of the data of the knot's diagram of a frame has a given
generic property and a knot complex with hooks of the ranks `R`. -/
theorem exists_path_knotComplex {a b : ℕ}
    (A : AnalyticData ((F.tripleW a b).pair 0 2 (by decide)))
    {P : (ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}
    (hP : A.HoldsForGenericPath P) {O : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ)
      (SymmetricProductSpace S d))} (hO : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d))) :
    ∃ J ∈ O, A.IsPath J ∧ P J ∧
      ∃ C : KnotFloer.KnotComplex ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)),
        C.differential =
            minusDifferential (range ∘ F.lower) (range ∘ F.core) (fun _ : Fin 1 => F.wPoint) J ∧
          IsGrading (range ∘ F.lower) (range ∘ F.core) (fun _ : Fin 1 => F.wPoint)
            (fun _ : Fin 1 => F.zPoint) J id C.maslov (fun x _ => (C.alexander x : ℚ)) ∧
          ∀ s, finrank (ZMod 2) (hatSurgeryHomology C s) = R s :=
  exists_path_of_sphereDiagram (hK a b) hs hhook A.meetsEveryRegion A.disjoint_closure
    (A.w_mem (0 : Fin 1)) F.μ.pos hP hO

include hK hs hhook in
/-- **The knot complexes of a frame.**  One constant `κ` makes, for all turns, all analytic data of
the knot's diagram of the frame and all properties generic for them, some path near the complex
structure have that property and a knot complex with the minus differential, normalised gradings,
Alexander grading `coreGrading + κ` and hooks of the ranks `R`. -/
theorem exists_shift_knotComplex
    (hodd : Odd (Nat.card ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))))
    {Hb H : Fin d → ℝ → ℝ} (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily
      (F.level F.μ) F.μ F.s₀ (fun _ => id) F.map Hb H) :
    ∃ κ : ℤ, ∀ (a b : ℕ) (A : AnalyticData ((F.tripleW a b).pair 0 2 (by decide)))
      {P : (ℝ → ∀ x : SymmetricProductSpace S d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop},
      A.HoldsForGenericPath P →
      ∀ {O : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))},
        O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)) →
        ∃ J ∈ O, A.IsPath J ∧ P J ∧
          ∃ C : KnotFloer.KnotComplex ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)),
            C.differential =
                minusDifferential (range ∘ F.lower) (range ∘ F.core) (fun _ : Fin 1 => F.wPoint) J ∧
              IsGrading (range ∘ F.lower) (range ∘ F.core) (fun _ : Fin 1 => F.wPoint)
                (fun _ : Fin 1 => F.zPoint) J id C.maslov (fun x _ => (C.alexander x : ℚ)) ∧
              (∀ v, C.alexander v = F.coreGrading Hb v.1 + κ) ∧
              ∀ s, finrank (ZMod 2) (hatSurgeryHomology C s) = R s := by
  have hv := isValid_knotDiagram hK
  have hfin : Finite ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) :=
    ((F.tripleW 0 0).pair 0 2 (by decide)).finite_generator
  have hoff : F.zPoint ∈ offCurves (range ∘ F.lower) (range ∘ F.core) := (hv 0 0).mem_offCurves
  have hjoin : ∀ x y : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)),
      Nonempty (WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.core)) x.1 y.1) :=
    fun x y => PointedDiagram.nonempty_whitneyClass_of_isSpanned (hv 0 0).isSpanned x y
  -- the translate of the level that is normalised, the same for all paths
  have key : ∀ {J : ℝ → ∀ x : SymmetricProductSpace S d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
      (C : KnotFloer.KnotComplex ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))),
      C.differential =
          minusDifferential (range ∘ F.lower) (range ∘ F.core) (fun _ : Fin 1 => F.wPoint) J →
      IsGrading (range ∘ F.lower) (range ∘ F.core) (fun _ : Fin 1 => F.wPoint)
        (fun _ : Fin 1 => F.zPoint) J id C.maslov (fun x _ => (C.alexander x : ℚ)) →
      ∃ k : ℤ, (∀ v, C.alexander v = F.coreGrading Hb v.1 + k) ∧
        ∀ s, ({v : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) |
            F.coreGrading Hb v.1 + k = -s}.ncard : ZMod 2) =
          {v : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) |
            F.coreGrading Hb v.1 + k = s}.ncard := fun C hC hgr => by
    obtain ⟨k, hk⟩ := exists_eq_coreGrading_add hW hjoin hgr
    refine ⟨k, hk, fun s => ?_⟩
    simpa only [hk] using natCast_ncard_alexander_neg hoff C hC hgr s
  obtain ⟨A₀⟩ := Diag.nonempty_analyticData ((F.tripleW 0 0).pair 0 2 (by decide))
  obtain ⟨J₀, -, -, -, C₀, hC₀, hgr₀, -⟩ := exists_path_knotComplex hK hs hhook A₀
    (P := fun _ => True) ⟨univ, IsGδ.univ, dense_univ, fun _ _ => trivial⟩ univ_mem
  obtain ⟨κ, -, hκ⟩ := key C₀ hC₀ hgr₀
  refine ⟨κ, fun a b A P hP O hO => ?_⟩
  obtain ⟨J, hJO, hJ, hPJ, C, hC, hgr, hR⟩ := exists_path_knotComplex hK hs hhook A hP hO
  obtain ⟨k, hk, hks⟩ := key C hC hgr
  obtain rfl := eq_of_symmetric_parities hodd
    (fun v : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) => F.coreGrading Hb v.1) hks hκ
  exact ⟨J, hJO, hJ, hPJ, C, hC, hgr, hk, hR⟩

end Surgery.WindingFrame

end FloerAnalysis

end
