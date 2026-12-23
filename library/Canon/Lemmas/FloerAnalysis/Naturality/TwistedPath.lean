/-
Generic paths on the torus of the three-sphere that do not stay at the complex structure.
-/
import Canon.Lemmas.FloerTheory.MovingStructure.Deformation
import Canon.Lemmas.FloerTheory.MovingStructure.Jump
import Canon.Lemmas.FloerTheory.MovingStructure.Torus
import Canon.Lemmas.FloerAnalysis.ConjugateTorus
import Canon.Lemmas.FloerAnalysis.Naturality.StabilisedVertex

/-!
# Other paths and complex structures on the standard diagram of genus one

A twist of the torus fixes the two circles of the standard diagram of genus one of the three-sphere
and the open set of its data.  It carries the complex structure to another nearly symmetric one,
whose discs are constant as well and cut out transversally.  So the diagram has more than one
generic path.  The torus embedded after the twist is the same embedded diagram with another complex
structure.

## Main results

* `FloerAnalysis.TwistedPath.movedPath_mem_genericPaths`: the carried structures are generic paths.
* `FloerAnalysis.TwistedPath.movedPath_ne`: they are not all the same.
* `FloerAnalysis.TwistedPath.vertex`: the diagram with these paths as a vertex.
* `FloerAnalysis.TwistedPath.otherStructure`: a vertex with another complex structure.
-/

open scoped Manifold ContDiff Real
open Set Metric HeegaardFloer FloerTheory.TorusTwist FloerAnalysis.StabilisationExample

noncomputable section

namespace FloerAnalysis.TwistedPath

open StabilisedVertex (crossing)
open HeegaardFloer.TorusShear (realMk dMk)

/-- The derivative of a map of a model of the symmetric product, in the preferred charts. -/
abbrev chartDeriv {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
    (F : X → X) (x : X) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) F x

/-- A map that fixes the points of a set fixes the velocities of the curves in it. -/
theorem chartDeriv_eq_of_mem_tangentVectors {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] {F : X → X} (hF : MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) F)
    {T : Set X} (hT : ∀ x ∈ T, F x = x) {x : X} {v : Fin d → ℂ} (hv : v ∈ tangentVectors T x) :
    chartDeriv F x v = v := by
  obtain ⟨c, hc, hcT, rfl, rfl⟩ := hv
  have h := mfderiv_comp (0 : ℝ) (hF (c 0)) (hc.mdifferentiable (by simp) 0)
  rw [show F ∘ c = c from funext fun t => hT _ (hcT (mem_range_self t))] at h
  exact (DFunLike.congr_fun h (1 : ℝ)).symm

/-- The twists fix the points of the torus of the lower circle. -/
theorem symTwist_of_mem_lower (a : ℝ) {x : SymmetricProductSpace AngleTorus 1}
    (hx : x ∈ torus (TorusModel.meridian (Circle.exp π))) : symTwist a x = x := by
  obtain ⟨p, hp, rfl⟩ := hx
  refine pointDiffeo.injective ((pointDiffeo_symTwist a _).trans ?_)
  rw [pointDiffeo_mk]
  exact (twist_eq_self_of_snd _ (hp 0)).trans (pointDiffeo_mk p).symm

/-- The twists fix the points of the torus of the upper circle. -/
theorem symTwist_of_mem_upper (a : ℝ) {x : SymmetricProductSpace AngleTorus 1}
    (hx : x ∈ torus (TorusModel.longitude (Circle.exp π))) : symTwist a x = x := by
  obtain ⟨p, hp, rfl⟩ := hx
  refine pointDiffeo.injective ((pointDiffeo_symTwist a _).trans ?_)
  rw [pointDiffeo_mk]
  exact (twist_eq_self_of_fst _ (hp 0)).trans (pointDiffeo_mk p).symm

/-- At the crossing the twists have the identity as derivative. -/
theorem chartDeriv_symTwist_crossing (a : ℝ) :
    chartDeriv (symTwist a) crossing = ContinuousLinearMap.id ℝ (Fin 1 → ℂ) := by
  obtain ⟨L, hL, b, hb, hLb⟩ := TorusCrossing.exists_hasMFDerivAt_entry (c := ⟨π, π⟩)
  have hinj : Function.Injective L := fun v v' h => by
    rw [hLb, hLb] at h
    exact funext fun k => Subsingleton.elim k 0 ▸ mul_left_cancel₀ hb h
  have hF : MDifferentiable 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (symTwist a) :=
    (symTwist a).mdifferentiable (by simp)
  have hlow : ∀ w : Fin 1 → ℂ, (L w).im = 0 → chartDeriv (symTwist a) crossing w = w := fun w hw =>
    chartDeriv_eq_of_mem_tangentVectors hF (fun x hx => symTwist_of_mem_lower a hx)
      ((TorusCrossing.tangentVectors_meridian hL hinj).ge hw)
  have hupp : ∀ w : Fin 1 → ℂ, (L w).re = 0 → chartDeriv (symTwist a) crossing w = w := fun w hw =>
    chartDeriv_eq_of_mem_tangentVectors hF (fun x hx => symTwist_of_mem_upper a hx)
      ((TorusCrossing.tangentVectors_longitude hL hinj).ge hw)
  refine ContinuousLinearMap.ext fun v => ?_
  have hL' : ∀ z : ℂ, L (fun _ => b⁻¹ * z) = z := fun z =>
    (hLb _).trans (mul_inv_cancel_left₀ hb z)
  have hv : v = (fun _ => b⁻¹ * ((L v).re : ℂ)) + fun _ => b⁻¹ * ((L v).im * Complex.I) :=
    hinj (by rw [map_add, hL', hL', Complex.re_add_im])
  rw [hv, map_add, hlow _ (by rw [hL', Complex.ofReal_im]), hupp _ (by rw [hL']; simp)]
  rfl

/-- At the crossing the carried structures are the complex structure. -/
theorem movedI_crossing (a s : ℝ) (v : Fin 1 → ℂ) :
    (show Fin 1 → ℂ from movedI a s crossing v) = Complex.I • v := by
  have hx : symTwist a crossing = crossing := symTwist_of_mem_lower a ⟨_, fun _ => rfl, rfl⟩
  have h := NearlySymmetricTransport.intertwines_transport (symTwist a)
    (complexStructurePath (SymmetricProductSpace AngleTorus 1)) s crossing v
  have key : ∀ y : SymmetricProductSpace AngleTorus 1, y = crossing →
      (show Fin 1 → ℂ from movedI a s y v) = (show Fin 1 → ℂ from movedI a s crossing v) := by
    rintro y rfl
    rfl
  have hd := fun w => DFunLike.congr_fun (chartDeriv_symTwist_crossing a) w
  refine (key _ hx).symm.trans ?_
  have h1 : (show Fin 1 → ℂ from movedI a s (symTwist a crossing) (chartDeriv (symTwist a) crossing v)) =
      chartDeriv (symTwist a) crossing (Complex.I • v) := h.symm
  rw [hd, hd] at h1
  exact h1

/-- A disc between the two circles that is holomorphic for a carried structure is the constant one
at the crossing. -/
theorem eq_const {a : ℝ} {x y : SymmetricProductSpace AngleTorus 1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hW : IsWhitneyDisk (torus (TorusModel.meridian (Circle.exp π)))
      (torus (TorusModel.longitude (Circle.exp π))) x y u)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) (movedI a) u) :
    u = ContinuousMap.const _ crossing := by
  have hint := (NearlySymmetricTransport.intertwines_transport (symTwist a)
    (complexStructurePath (SymmetricProductSpace AngleTorus 1))).symm
  have hv := ModuliTransport.isHolomorphicDisk_comp hint hu
  have hlow : ∀ z ∈ torus (TorusModel.meridian (Circle.exp π)), (symTwist a).symm z = z :=
    fun z hz => (symTwist a).symm_apply_eq.2 (symTwist_of_mem_lower a hz).symm
  have hupp : ∀ z ∈ torus (TorusModel.longitude (Circle.exp π)), (symTwist a).symm z = z :=
    fun z hz => (symTwist a).symm_apply_eq.2 (symTwist_of_mem_upper a hz).symm
  obtain ⟨h1, h2, h3, h4⟩ := hW
  have hn : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (symTwist a).symm (u z) = u z := fun z hz =>
    (le_total 0 (z : ℂ).re).elim (fun h => hlow _ (h3 z hz h)) fun h => hupp _ (h4 z hz h)
  have hW' : IsWhitneyDisk (torus (TorusModel.meridian (Circle.exp π)))
      (torus (TorusModel.longitude (Circle.exp π))) x y
      (((symTwist a).symm.toHomeomorph : C(_, _)).comp u) :=
    ⟨fun z hz => (hn z (by rw [hz]; simp)).trans (h1 z hz),
      fun z hz => (hn z (by rw [hz]; simp)).trans (h2 z hz),
      fun z hz h => (hn z hz).symm ▸ h3 z hz h, fun z hz h => (hn z hz).symm ▸ h4 z hz h⟩
  have hc := TorusDiscs.eq_const π π hW' hv
  refine ContinuousMap.ext fun z => ?_
  exact ((symTwist a).symm_apply_eq.1 (DFunLike.congr_fun hc z)).trans
    (symTwist_of_mem_lower a ⟨_, fun _ => rfl, rfl⟩)

/-- The carried structure as a path on the standard diagram. -/
abbrev movedPath (a : ℝ) : cliffordBase.StructurePath := movedI a

/-- The moduli spaces of a carried structure are cut out transversally: the one disc is the constant
one at the crossing, where the structure is the complex structure. -/
theorem isTransverse_movedPath (a : ℝ) :
    GenericPaths.IsTransverse SymmetricProductSpace.mk (range ∘ cliffordBase.lower)
      (range ∘ cliffordBase.upper) (movedPath a) := by
  show GenericPaths.IsTransverse SymmetricProductSpace.mk (range ∘ TorusSphereMaps.lowerCircle)
    (range ∘ TorusSphereMaps.upperCircle) (movedI a)
  rw [TorusSphereMaps.range_lowerCircle, TorusSphereMaps.range_upperCircle]
  rintro ⟨x, hx⟩ ⟨y, hy⟩ φ u ⟨-, hW, rfl, hhol⟩
  obtain rfl := eq_const hW hhol
  obtain ⟨r, hr, hmap, hlin, hsurj⟩ := StabilisedVertex.exists_stripRep hx hy hW
  have hJ : ∀ (s : ℝ) (p : ℝ × ℝ) (v : Fin 1 → ℂ),
      (show Fin 1 → ℂ from movedI a s (r.map p) v) = Complex.I • v := fun s p v => by
    rw [hmap]
    exact movedI_crossing a s v
  have hop : r.operator (movedI a) =
      familyOperator r fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s := by
    funext ξ p
    by_cases hp : p ∈ strip
    · simp only [familyOperator, StripRep.operator, if_pos hp]
      congr 3
      exact hJ _ _ _
    · simp only [familyOperator, StripRep.operator, if_neg hp]
  refine ⟨r, hr, fun p _ => ?_, ?_, hop ▸ hsurj⟩
  · rw [hmap]
    unfold diskExtension
    split <;> rfl
  · intro ξ hξ p hp
    have h := hlin ξ hξ p hp
    have h0 : fderiv ℝ (fun p' => extChartAt 𝓘(ℝ, Fin 1 → ℂ) (r.map p) (r.map p')) p (0, 1) = 0 := by
      simp only [hmap]
      rw [fderiv_const_apply]
      rfl
    rw [h0, map_zero, add_zero] at h ⊢
    rw [hop, h]
    congr 1
    exact (hJ _ _ _).symm

/-- **The carried structures are generic paths.** -/
theorem movedPath_mem_genericPaths (a : ℝ) : movedPath a ∈ GenericPaths cliffordBase := by
  obtain ⟨J₀, hd, hJ₀⟩ := cliffordBase.exists_isNearlySymmetric
  have hp : ∀ b : ℝ, IsNearlySymmetricPathFor SymmetricProductSpace.mk cliffordBase.nearDiagonal
      cliffordBase.metric (movedPath b) := fun b =>
    isNearlySymmetricPathFor_moved b (by
      rintro _ ⟨q, hq, rfl⟩
      rw [pointDiffeo_mk]
      exact one_half_pos.trans hq.1) hd.2.2.2.2.2.2
  have h0 : IsNearlySymmetric (range ∘ cliffordBase.lower) (range ∘ cliffordBase.upper)
      cliffordBase.marked cliffordBase.nearDiagonal cliffordBase.metric
      (complexStructure cliffordBase.SymProduct) :=
    ⟨hd, ComplexStructurePath.isNearlySymmetricPathFor_smul_I hd.2.2.2.1 _⟩
  refine ⟨hp a, ⟨{F | IsNearlySymmetric (range ∘ cliffordBase.lower) (range ∘ cliffordBase.upper)
      cliffordBase.marked cliffordBase.nearDiagonal cliffordBase.metric F},
      ⟨⟨univ, isOpen_univ, (inter_univ _).symm⟩, h0, ?_, TorusSpheres.isSphereFree _ _ _ _⟩,
      fun r hr => ⟨hd, ?_⟩⟩, isTransverse_movedPath a⟩
  · have := NearlySymmetricContractible.contractibleSpace hd.2.2.2.1 hd.2.2.2.2.2.2 ⟨J₀, hJ₀⟩
    exact (Homeomorph.setCongr (Set.ext fun F => ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩ :
      {F : EndomorphismField 𝓘(ℝ, Fin (cliffordBase.genus + 1 - 1) → ℂ)
        cliffordBase.SymProduct | IsNearlySymmetric (range ∘ cliffordBase.lower)
          (range ∘ cliffordBase.upper) cliffordBase.marked cliffordBase.nearDiagonal
          cliffordBase.metric F} =
        NearlySymmetricContractible.structures cliffordBase.nearDiagonal
          cliffordBase.metric)).contractibleSpace
  · exact hp a

/-- A nontrivial twist carries the complex structure to another structure. -/
theorem movedPath_ne {a : ℝ} (ha : a ≠ 0) : movedPath a 0 ≠ movedPath 0 0 := fun h => by
  have hint := fun b x v => NearlySymmetricTransport.intertwines_transport (symTwist b)
    (complexStructurePath (SymmetricProductSpace AngleTorus 1)) 0 x v
  -- without a twist the structure is the complex structure
  have h0 : ∀ (x : SymmetricProductSpace AngleTorus 1) (v : Fin 1 → ℂ),
      (show Fin 1 → ℂ from movedI 0 0 x v) = Complex.I • v := fun x v => by
    have hx := hint 0 x v
    rw [symTwist_zero] at hx
    erw [mfderiv_id] at hx
    exact hx.symm
  obtain ⟨p, w, hpw⟩ := FloerTheory.MovingStructure.exists_twistDeriv_smul_ne (neg_ne_zero.2 ha)
  let x : SymmetricProductSpace AngleTorus 1 := realMk fun _ => p
  let v : Fin 1 → ℂ := dMk (fun _ => p) fun _ => w
  have hx : pointDiffeo x = p := pointDiffeo_mk _
  have hv : dPoint x v = w := mfderiv_pointDiffeo_dMk _ _
  have h1 : chartDeriv (symTwist a) x (Complex.I • v) =
      Complex.I • (show Fin 1 → ℂ from chartDeriv (symTwist a) x v) :=
    (hint a x v).trans ((congrFun (congrArg DFunLike.coe (congrFun h _)) _).trans (h0 _ _))
  have h2 : twistDeriv (-a) (pointDiffeo x) (dPoint x (Complex.I • v)) =
      Complex.I * twistDeriv (-a) (pointDiffeo x) (dPoint x v) :=
    (mfderiv_symTwist a x _).symm.trans ((congrArg (dPoint _) h1).trans
      ((mfderiv_pointDiffeo_smul _ _).trans (congrArg _ (mfderiv_symTwist a x v))))
  rw [mfderiv_pointDiffeo_smul, hv, hx] at h2
  exact hpw h2

/-- The standard diagram of genus one with a carried structure as its path. -/
def vertex (f : Flavour) (s : ConjugateTorus.cliffordSphere.SpinClass) (a : ℝ) :
    FloerVertex ConjugateTorus.cliffordSphere f s where
  diagram := cliffordBase
  path := movedPath a
  inclusion_basepoint := rfl
  isAdmissible := ConjugateTorus.isAdmissibleFor_of_marked cliffordBase rfl f s
  mem_generic := movedPath_mem_genericPaths a

/-- The twists fix the circles and the basepoint of the diagram. -/
theorem isTwist (a : ℝ) : FloerTheory.MovingStructure.IsTwist cliffordBase (twistDiffeo a) :=
  ⟨isSurfaceComplexStructure_twist cliffordBase.isDiagram.complexStructure a,
    fun _ => funext fun _ => twist_eq_self_of_snd a rfl,
    fun _ => funext fun _ => twist_eq_self_of_fst a rfl,
    twist_eq_self_of_nonneg a (by simp [cliffordBase, AngleTorus.mk])⟩

/-- A vertex with one marked point, with another complex structure on its embedded diagram: the
surface is embedded after a map `g` that fixes the circles and the basepoint. -/
def otherStructure {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} (n : FloerVertex X f s)
    {g : n.diagram.Surface → n.diagram.Surface}
    (hg : FloerTheory.MovingStructure.IsTwist n.diagram g)
    (hm : n.diagram.marked = {n.diagram.basepoint}) : FloerVertex X f s where
  diagram := FloerTheory.MovingStructure.twistedDiagram n.diagram g hg
  path := n.path
  inclusion_basepoint := (congrArg n.diagram.inclusion hg.basepoint).trans n.inclusion_basepoint
  isAdmissible := ConjugateTorus.isAdmissibleFor_of_marked
    (FloerTheory.MovingStructure.twistedDiagram n.diagram g hg) hm f s
  mem_generic := ⟨n.mem_generic.1, n.mem_generic.2.1, n.mem_generic.2.2⟩

end FloerAnalysis.TwistedPath
