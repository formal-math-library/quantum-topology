/-
The stabilised diagram of genus one of the three-sphere as a vertex.
-/
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.FloerAnalysis.ConjugateTorus
import Canon.Lemmas.FloerAnalysis.Naturality.StabilisedSphere
import Canon.Lemmas.FloerAnalysis.Naturality.TorusConstantDiscs
import Canon.Lemmas.FloerAnalysis.Naturality.TorusSphereFree
import Canon.Lemmas.FloerAnalysis.Naturality.TransverseCrossing
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.HeegaardFloer.NearlySymmetricContractible

/-!
# The stabilised diagram as a vertex

The diagram of genus one that the diagram of genus zero of the three-sphere stabilises to is
admissible for every flavour and structure, as the basepoint is its one marked point, and the path
at the complex structure is generic: every disc is the constant one at the one crossing.  The
family that stays at the complex structure is regular and counts one strip, at multiplicity zero.

## Main results

* `FloerAnalysis.StabilisedVertex.isAdmissibleFor`: the diagram is admissible.
* `FloerAnalysis.StabilisedVertex.mem_genericPaths`: the complex structure is a generic path.
* `FloerAnalysis.StabilisedVertex.isRegularStripFamily`,
  `FloerAnalysis.StabilisedVertex.continuationCount_eq`: the constant family and its count.
-/

open scoped Manifold ContDiff Real

open Set Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis.StabilisedVertex

open StabilisationExample (stabilisedBase baseSphere)

/-- The crossing of the two circles. -/
abbrev crossing : SymmetricProductSpace AngleTorus 1 :=
  SymmetricProductSpace.mk fun _ : Fin 1 => AngleTorus.mk (Circle.exp π) (Circle.exp π)

/-- The path at the complex structure. -/
abbrev path : stabilisedBase.StructurePath :=
  fun _ => complexStructure stabilisedBase.SymProduct

/-- The diagram is admissible for every flavour and structure. -/
theorem isAdmissibleFor (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    stabilisedBase.IsAdmissibleFor f s :=
  ConjugateTorus.isAdmissibleFor_of_marked stabilisedBase rfl f s

/-- The one generator of the diagram is the crossing. -/
theorem coe_generator (z : stabilisedBase.Generator) :
    (z.1 : SymmetricProductSpace AngleTorus 1) = crossing := by
  have h : z.1 ∈ torus (range ∘ TorusSphereMaps.lowerCircle) ∩
      torus (range ∘ TorusSphereMaps.upperCircle) := z.2
  rw [TorusSphereMaps.range_lowerCircle, TorusSphereMaps.range_upperCircle,
    TorusModel.torus_inter_torus] at h
  exact h

/-- The diagram has at most one generator of every structure. -/
theorem subsingleton_spinGenerators (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) :
    Subsingleton (stabilisedBase.spinGenerators s) :=
  ⟨fun p q => Subtype.ext (Subtype.ext ((coe_generator p.1).trans (coe_generator q.1).symm))⟩

/-- A disc between the two circles that is holomorphic for the complex structure is the constant
one at the crossing. -/
theorem eq_const {x y : SymmetricProductSpace AngleTorus 1}
    {φ : WhitneyClass (torus (TorusModel.meridian (Circle.exp π)))
      (torus (TorusModel.longitude (Circle.exp π))) x y}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ)
      (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1))
      (torus (TorusModel.meridian (Circle.exp π))) (torus (TorusModel.longitude (Circle.exp π)))
      x y φ) :
    u = ContinuousMap.const _ crossing := by
  obtain ⟨-, hW, -, hhol⟩ := hu
  exact TorusDiscs.eq_const π π hW hhol

/-- The constant disc at the crossing is regular for the family at the complex structure. -/
theorem exists_stripRep {x y : SymmetricProductSpace AngleTorus 1}
    (hx : x ∈ torus (TorusModel.meridian (Circle.exp π)) ∩
      torus (TorusModel.longitude (Circle.exp π)))
    (hy : y ∈ torus (TorusModel.meridian (Circle.exp π)) ∩
      torus (TorusModel.longitude (Circle.exp π)))
    (hW : IsWhitneyDisk (torus (TorusModel.meridian (Circle.exp π)))
      (torus (TorusModel.longitude (Circle.exp π))) x y
      (ContinuousMap.const (closedBall (0 : ℂ) 1) crossing)) :
    ∃ r : StripRep 1 (SymmetricProductSpace AngleTorus 1), r.IsOver (Quot.mk _ ⟨_, hW⟩) ∧
      (∀ p, r.map p = crossing) ∧
      IsFamilyLinearization r
        (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s) ∧
      SurjOn (familyOperator r fun s _ =>
          complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
        (stripSections 1) (stripTargets 1) := by
  rw [TorusModel.torus_inter_torus] at hx hy
  obtain rfl : x = crossing := hx
  obtain rfl : y = crossing := hy
  exact TorusCrossing.exists_stripRep_point ⟨π, π⟩ hW

/-- The moduli spaces at the complex structure are cut out transversally. -/
theorem isTransverse :
    GenericPaths.IsTransverse SymmetricProductSpace.mk (range ∘ stabilisedBase.lower)
      (range ∘ stabilisedBase.upper) path := by
  show GenericPaths.IsTransverse SymmetricProductSpace.mk (range ∘ TorusSphereMaps.lowerCircle)
    (range ∘ TorusSphereMaps.upperCircle)
    (complexStructurePath (SymmetricProductSpace AngleTorus 1))
  rw [TorusSphereMaps.range_lowerCircle, TorusSphereMaps.range_upperCircle]
  rintro ⟨x, hx⟩ ⟨y, hy⟩ φ u hu
  obtain rfl := eq_const hu
  obtain ⟨-, hW, rfl, -⟩ := hu
  obtain ⟨r, hr, hmap, hlin, hsurj⟩ := exists_stripRep hx hy hW
  refine ⟨r, hr, fun p _ => ?_, hlin, hsurj⟩
  rw [hmap]
  unfold diskExtension
  split <;> rfl

/-- The complex structure is nearly symmetric for the data of the diagram. -/
theorem isNearlySymmetricPathFor :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk stabilisedBase.nearDiagonal
      stabilisedBase.metric path :=
  ConjugateTorus.isNearlySymmetric_complexPath stabilisedBase rfl

/-- The path at the complex structure is generic: the nearly symmetric structures are contractible
and the torus has no spheres. -/
theorem mem_genericPaths : path ∈ GenericPaths stabilisedBase := by
  obtain ⟨J₀, hd, hJ₀⟩ := stabilisedBase.exists_isNearlySymmetric
  have h0 : IsNearlySymmetric (range ∘ stabilisedBase.lower) (range ∘ stabilisedBase.upper)
      stabilisedBase.marked stabilisedBase.nearDiagonal stabilisedBase.metric
      (complexStructure stabilisedBase.SymProduct) :=
    ⟨hd, isNearlySymmetricPathFor⟩
  refine ⟨isNearlySymmetricPathFor,
    ⟨{F | IsNearlySymmetric (range ∘ stabilisedBase.lower) (range ∘ stabilisedBase.upper)
      stabilisedBase.marked stabilisedBase.nearDiagonal stabilisedBase.metric F},
      ⟨⟨univ, isOpen_univ, (inter_univ _).symm⟩, h0, ?_, TorusSpheres.isSphereFree _ _ _ _⟩,
      fun _ _ => h0⟩, isTransverse⟩
  have := NearlySymmetricContractible.contractibleSpace hd.2.2.2.1 hd.2.2.2.2.2.2 ⟨J₀, hJ₀⟩
  exact (Homeomorph.setCongr (Set.ext fun F => ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩ :
    {F : EndomorphismField 𝓘(ℝ, Fin (stabilisedBase.genus + 1 - 1) → ℂ)
      stabilisedBase.SymProduct | IsNearlySymmetric (range ∘ stabilisedBase.lower)
        (range ∘ stabilisedBase.upper) stabilisedBase.marked stabilisedBase.nearDiagonal
        stabilisedBase.metric F} =
      NearlySymmetricContractible.structures stabilisedBase.nearDiagonal
        stabilisedBase.metric)).contractibleSpace

/-- A strip of the family that stays at the complex structure is the constant one at the
crossing. -/
theorem eq_const_of_mem_continuationModuli {x y : SymmetricProductSpace AngleTorus 1}
    {φ : WhitneyClass (torus (TorusModel.meridian (Circle.exp π)))
      (torus (TorusModel.longitude (Circle.exp π))) x y}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hu : u ∈ continuationModuli 𝓘(ℝ, Fin 1 → ℂ)
      (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
      (torus (TorusModel.meridian (Circle.exp π))) (torus (TorusModel.longitude (Circle.exp π)))
      x y φ) :
    IsWhitneyDisk (torus (TorusModel.meridian (Circle.exp π)))
        (torus (TorusModel.longitude (Circle.exp π))) x y u ∧
      u = ContinuousMap.const _ crossing :=
  let ⟨_, hW, _, hhol⟩ := hu
  ⟨hW, TorusDiscs.eq_const π π hW hhol⟩

/-- The family that stays at the complex structure is regular. -/
theorem isRegularStripFamily :
    IsRegularStripFamily (range ∘ stabilisedBase.lower) (range ∘ stabilisedBase.upper)
      (fun s _ => path s) := by
  show IsRegularStripFamily (range ∘ TorusSphereMaps.lowerCircle)
    (range ∘ TorusSphereMaps.upperCircle)
    (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
  rw [TorusSphereMaps.range_lowerCircle, TorusSphereMaps.range_upperCircle]
  refine ⟨fun x hx y hy φ u hu => ?_, fun x _ y _ φ _ => Set.Subsingleton.finite
    fun u hu u' hu' => (eq_const_of_mem_continuationModuli hu).2.trans
      (eq_const_of_mem_continuationModuli hu').2.symm⟩
  obtain rfl := (eq_const_of_mem_continuationModuli hu).2
  obtain ⟨-, hW, rfl, -⟩ := hu
  obtain ⟨r, hr, hmap, hlin, hsurj⟩ := exists_stripRep hx hy hW
  refine ⟨r, hr, fun p _ => ?_, hlin, hsurj⟩
  rw [hmap]
  unfold diskExtension
  split <;> rfl

/-- The constant family counts one strip, at multiplicity zero. -/
theorem continuationCount_eq (x y : stabilisedBase.Generator) (n : ℤ) :
    continuationCount (range ∘ stabilisedBase.lower) (range ∘ stabilisedBase.upper)
      stabilisedBase.basepoint (fun s _ => path s) x.1 y.1 n = if n = 0 then 1 else 0 := by
  show continuationCount (range ∘ TorusSphereMaps.lowerCircle)
    (range ∘ TorusSphereMaps.upperCircle) (AngleTorus.mk 1 1)
    (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
    (x.1 : SymmetricProductSpace AngleTorus 1) (y.1 : SymmetricProductSpace AngleTorus 1) n = _
  rw [coe_generator x, coe_generator y, TorusSphereMaps.range_lowerCircle,
    TorusSphereMaps.range_upperCircle]
  have hz : (1 : Circle) ≠ Circle.exp π := Circle.exp_pi_ne_one.symm
  have hx : crossing ∈ torus (TorusModel.meridian (Circle.exp π)) ∩
      torus (TorusModel.longitude (Circle.exp π)) := by
    rw [TorusModel.torus_inter_torus]; rfl
  set c : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1) :=
    ContinuousMap.const _ crossing with hcdef
  have hW : IsWhitneyDisk (torus (TorusModel.meridian (Circle.exp π)))
      (torus (TorusModel.longitude (Circle.exp π))) crossing crossing c :=
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hx.1, fun _ _ _ => hx.2⟩
  have hev : ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension c z = crossing := fun z hz => by
    simp [c, diskExtension, dif_pos hz]
  have h0 : HasClassMultiplicity SymmetricProductSpace.mk (TorusModel.meridian (Circle.exp π))
      (TorusModel.longitude (Circle.exp π)) (AngleTorus.mk 1 1) (Quot.mk _ ⟨c, hW⟩) 0 := by
    refine ⟨c, hW, rfl, ∅, 0, fun z hz' => ⟨?_, fun h => absurd h (by simp)⟩,
      fun z h => absurd h (by simp), by simp⟩
    rintro ⟨p, hp, k, hk⟩
    rw [hev z hz'] at hp
    rw [TorusModel.mk_injective hp] at hk
    exact absurd (congrArg Prod.fst hk) hz.symm
  have key : ∀ φ u, u ∈ continuationModuli 𝓘(ℝ, Fin 1 → ℂ)
      (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
      (torus (TorusModel.meridian (Circle.exp π))) (torus (TorusModel.longitude (Circle.exp π)))
      crossing crossing φ → u = c ∧ φ = Quot.mk _ ⟨c, hW⟩ := by
    intro φ u hu
    obtain ⟨-, hu'⟩ := eq_const_of_mem_continuationModuli hu
    obtain ⟨-, _, hφ, -⟩ := hu
    subst hu'
    exact ⟨rfl, hφ.symm⟩
  have hmem : c ∈ continuationModuli 𝓘(ℝ, Fin 1 → ℂ)
      (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
      (torus (TorusModel.meridian (Circle.exp π))) (torus (TorusModel.longitude (Circle.exp π)))
      crossing crossing (Quot.mk _ ⟨c, hW⟩) := by
    have hev' : ∀ z ∈ ball (0 : ℂ) 1, diskExtension c z = crossing :=
      fun z hz => hev z (ball_subset_closedBall hz)
    have hfam : IsAlmostComplexFamily 𝓘(ℝ, Fin 1 → ℂ)
        (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s) :=
      let h := ComplexStructurePath.isAlmostComplexPath_smul_I
        (E := Fin 1 → ℂ) (X := SymmetricProductSpace AngleTorus 1)
      ⟨fun s hs _ => h.1 s hs, h.2.comp (((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd).contMDiffOn (f := fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin 1 → ℂ)
          (SymmetricProductSpace AngleTorus 1) => (a.1.1, a.2)))
        fun a ha => ⟨ha.1.1, mem_univ _⟩⟩
    refine ⟨hfam, hW, rfl,
      contMDiffOn_const.congr hev', fun z hz => ?_⟩
    rw [(Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hev').mfderiv_eq, mfderiv_const]
    exact (map_zero _).symm
  have huniq : ∀ m, HasClassMultiplicity SymmetricProductSpace.mk
      (TorusModel.meridian (Circle.exp π)) (TorusModel.longitude (Circle.exp π))
      (AngleTorus.mk 1 1) (Quot.mk _ ⟨c, hW⟩) m ↔ m = 0 := fun m =>
    ⟨fun h => DiagramClasses.hasClassMultiplicity_unique
      (a := TorusModel.meridian (Circle.exp π)) (b := TorusModel.longitude (Circle.exp π))
      (fun _ h' => hz h') (fun _ h' => hz h') h h0, fun h => h ▸ h0⟩
  unfold continuationCount
  split_ifs with hn
  · subst hn
    have hset : ∀ u, (∃ φ : WhitneyClass (torus (TorusModel.meridian (Circle.exp π)))
        (torus (TorusModel.longitude (Circle.exp π))) crossing crossing,
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (TorusModel.meridian (Circle.exp π))
          (TorusModel.longitude (Circle.exp π)) φ μ ↔ μ = 0) ∧
        (∀ m, HasClassMultiplicity SymmetricProductSpace.mk (TorusModel.meridian (Circle.exp π))
          (TorusModel.longitude (Circle.exp π)) (AngleTorus.mk 1 1) φ m ↔ m = 0) ∧
        u ∈ continuationModuli 𝓘(ℝ, Fin 1 → ℂ)
          (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s)
          (torus (TorusModel.meridian (Circle.exp π)))
          (torus (TorusModel.longitude (Circle.exp π))) crossing crossing φ) ↔ u = c := fun u =>
      ⟨fun ⟨φ, _, _, hu⟩ => (key φ u hu).1, fun h =>
        ⟨_, TorusModel.isMaslovIndex_iff hx hx _, huniq, h ▸ hmem⟩⟩
    simp [hset]
  · refine (congrArg (fun U : Set _ => (U.ncard : ZMod 2)) (eq_empty_of_forall_notMem ?_)).trans
      (by simp)
    rintro u ⟨φ, -, hm, hu⟩
    exact hn ((hm 0).1 ((key φ u hu).2 ▸ h0)).symm

end FloerAnalysis.StabilisedVertex
