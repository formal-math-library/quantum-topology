/-
The curves of a genus one free splitting which bound singular discs in the sides.
-/
import Canon.Bridge.Proofs.Waldhausen.GenusOne.LatticeKernels
import Canon.Bridge.Proofs.Waldhausen.GenusOne.SideGroups
import Canon.Bridge.Proofs.Waldhausen.GenusOne.TorusPlane
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.EdgeCircleMap
import Canon.Other.Proofs.Lemmas.Topology.CircleCollapse
import Canon.Other.Proofs.Lemmas.Topology.DiscKernel
import Canon.Other.Proofs.Lemmas.Topology.FundamentalGroupFG

/-!
# The two null curves of a free splitting of genus one

For a free splitting of genus one of a simply connected compact three-manifold the torus has
coordinates in which the first axis bounds a singular disc in the nonnegative side and the second
axis one in the nonpositive side.  Neither side kills the whole torus, by half lives, half dies;
so by the theorem of Seifert and van Kampen both groups are infinite cyclic and the two kernels
make up a basis of the lattice.

* `WaldhausenSphere.exists_planeCover_discs`: the coordinates and the discs.
-/

open Set Filter Function Topology Metric
open scoped Manifold ContDiff unitInterval Real
open Path.Homotopic.Quotient (mk)

noncomputable section

namespace WaldhausenSphere

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}
  {Y : Type} [TopologicalSpace Y]

namespace PlaneCover

/-- A plane cover as a map onto the zero set. -/
def proj (f : PlaneCover h) : C(ℝ × ℝ, {x // h x = 0}) :=
  ⟨fun p => ⟨f.toFun p, f.map_eq_zero p⟩, f.continuous.subtype_mk _⟩

/-- The map of a plane cover has period one in the first coordinate. -/
theorem proj_add_one_fst (f : PlaneCover h) (u v : ℝ) : f.proj (u + 1, v) = f.proj (u, v) :=
  Subtype.ext (by simpa [latticePoint, proj] using f.apply_add (u, v) (1, 0))

/-- The map of a plane cover has period one in the second coordinate. -/
theorem proj_add_one_snd (f : PlaneCover h) (u v : ℝ) : f.proj (u, v + 1) = f.proj (u, v) :=
  Subtype.ext (by simpa [latticePoint, proj] using f.apply_add (u, v) (0, 1))

/-- The classes of the straight loops of the torus, carried by a map of the zero set. -/
def lattice (f : PlaneCover h) (j : C({x // h x = 0}, Y)) :
    Multiplicative (ℤ × ℤ) →* FundamentalGroup Y (j (f.proj 0)) :=
  FundamentalGroup.gridHom (F := j ∘ f.proj) (j.continuous.comp f.proj.continuous)
    (fun u v => congrArg j (f.proj_add_one_fst u v))
    (fun u v => congrArg j (f.proj_add_one_snd u v)) (x := 0) rfl

/-- Every loop of the zero set is straight up to homotopy. -/
theorem exists_lattice_eq (f : PlaneCover h) (z : FundamentalGroup {x // h x = 0} (f.proj 0)) :
    ∃ a, f.lattice (ContinuousMap.id _) a = z := by
  induction z using Path.Homotopic.Quotient.ind with | mk l =>
  obtain ⟨Γ, hΓ, hΓ0⟩ :=
    f.isCoveringMap.exists_path_lifts l.toContinuousMap 0 (by exact l.source)
  have hlift : ∀ t, f.proj (Γ t) = l t := fun t => congrFun hΓ t
  obtain ⟨a, ha⟩ := (f.apply_eq_iff 0 (Γ 1)).1
    (congrArg Subtype.val ((hlift 1).trans l.target)).symm
  rw [zero_add] at ha
  let c : Path (0 : ℝ × ℝ) (0 + latticePoint a) :=
    { toFun := Γ
      continuous_toFun := Γ.continuous
      source' := hΓ0
      target' := by rw [zero_add]; exact ha }
  have hend : f.proj (0 + latticePoint a) = f.proj 0 := Subtype.ext (f.apply_add 0 a)
  refine ⟨Multiplicative.ofAdd a, congrArg FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.eq.2 ?_)⟩
  rw [show l = FundamentalGroup.planePath f.proj.continuous c rfl hend from
    Path.ext (funext fun t => (hlift t).symm)]
  exact FundamentalGroup.planePath_homotopic f.proj.continuous _ c rfl hend

/-- A map of the circle without real lift on the zero set keeps some lattice class alive. -/
theorem lattice_ne_one (f : PlaneCover h) (j : C({x // h x = 0}, Y)) (G : C(Y, Circle))
    (hG : ¬ ∃ θ : {x // h x = 0} → ℝ, Continuous θ ∧ ∀ x, Circle.exp (θ x) = G (j x)) :
    f.lattice j ≠ 1 := by
  intro htriv
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (G (j (f.proj 0)))
  obtain ⟨θ, ⟨-, hθ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ((G.comp j).comp f.proj) 0 e₀ he₀
  have hlift : ∀ p, Circle.exp (θ p) = G (j (f.proj p)) := fun p => congrFun hθ p
  have hadd : ∀ (a : ℤ × ℤ) p, f.proj (p + latticePoint a) = f.proj p := fun a p =>
    Subtype.ext (f.apply_add p a)
  have hper : ∀ (a : ℤ × ℤ) p, θ (p + latticePoint a) = θ p := by
    intro a
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (show Circle.exp (θ (latticePoint a)) = Circle.exp (θ 0)
      by rw [hlift, hlift, ← hadd a 0, zero_add])
    have hk0 : k = 0 := by
      let L : C(I, ℝ) := θ.comp
        (FundamentalGroup.planeSegment 0 (0 + latticePoint a)).toContinuousMap
      have e := Canon.windingHom_of_lift G
        (FundamentalGroup.gridLoop (F := j ∘ f.proj) (j.continuous.comp f.proj.continuous)
          (fun u v => congrArg j (f.proj_add_one_fst u v))
          (fun u v => congrArg j (f.proj_add_one_snd u v)) (x := 0) rfl a.1 a.2) L
        (fun s => hlift _) (k := k) (by
          simp only [L, ContinuousMap.comp_apply, Path.coe_toContinuousMap, Path.source,
            Path.target, zero_add]
          rw [hk]
          ring)
      have h1 : Canon.windingHom G _ (f.lattice j (Multiplicative.ofAdd a)) = 1 := by
        rw [htriv, MonoidHom.one_apply, map_one]
      exact Multiplicative.ofAdd.injective (e.symm.trans h1)
    have he := Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun p => θ (p + latticePoint a))
      (g₂ := θ) (by fun_prop) θ.continuous
      (funext fun p => by simp only [comp_apply, hlift, hadd]) 0 (by
        rw [zero_add, hk, hk0]
        simp)
    exact fun p => congrFun he p
  have hfac : Function.FactorsThrough θ f.proj := fun p q hpq => by
    obtain ⟨a, rfl⟩ := (f.apply_eq_iff p q).1 (congrArg Subtype.val hpq)
    exact (hper a p).symm
  refine hG ⟨f.isOpenQuotientMap.isQuotientMap.lift θ hfac, ContinuousMap.continuous _,
    fun x => ?_⟩
  obtain ⟨p, rfl⟩ := f.isOpenQuotientMap.surjective x
  show Circle.exp (f.isOpenQuotientMap.isQuotientMap.lift θ hfac (f.proj p)) = G (j (f.proj p))
  rw [show f.isOpenQuotientMap.isQuotientMap.lift θ hfac (f.proj p) = θ p from
    DFunLike.congr_fun (f.isOpenQuotientMap.isQuotientMap.lift_comp θ hfac) p]
  exact hlift p

end PlaneCover

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A null straight loop in a subset bounds a singular disc there. -/
theorem exists_disc_of_gridLoop {C : Set N} {F : ℝ × ℝ → C} (hF : Continuous F)
    (h₁ : ∀ u v, F (u + 1, v) = F (u, v)) (h₂ : ∀ u v, F (u, v + 1) = F (u, v)) (a : ℤ × ℤ)
    (ha : FundamentalGroup.gridHom hF h₁ h₂ (x := 0) rfl (Multiplicative.ofAdd a) = 1) :
    ∃ D : ℂ → N, ContinuousOn D (closedBall 0 1) ∧ MapsTo D (closedBall 0 1) C ∧
      ∀ t : I, D (Complex.exp ((2 * π * t : ℝ) * Complex.I)) = F ((t : ℝ) • latticePoint a) := by
  classical
  obtain ⟨D₀, hD₀⟩ := Canon.exists_disc_of_homotopic_refl (Path.Homotopic.Quotient.eq.1 ha)
  have hmem : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) 1 → Complex.orthonormalBasisOneI.repr z ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun z hz => by simpa using hz
  let D : ℂ → N := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then D₀ ⟨_, hmem z hz⟩ else (F 0 : N)
  have hD : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), D z = D₀ ⟨_, hmem z hz⟩ := fun z hz => dif_pos hz
  refine ⟨D, ?_, fun z hz => hD z hz ▸ (D₀ _).2, fun t => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (show Continuous fun z : closedBall (0 : ℂ) 1 => (D₀ ⟨_, hmem z z.2⟩ : N) from
      by fun_prop).congr fun z => (hD z z.2).symm
  · rw [hD _ (by simp [Complex.norm_exp])]
    calc (D₀ ⟨_, _⟩ : N) = D₀ ⟨Canon.rimLoop t, sphere_subset_closedBall (Canon.rimLoop t).2⟩ := by
          congr 2
          exact Subtype.ext (by simp [Canon.rimLoop, Canon.turnPolar]; rfl)
      _ = _ := by
          rw [hD₀ t, FundamentalGroup.gridLoop_apply]
          simp [latticePoint]

/-- A torus is not a sphere. -/
theorem isEmpty_homeomorph_sphere {S : Type} [TopologicalSpace S] (e : Circle × Circle ≃ₜ S) :
    IsEmpty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨fun φ => ?_⟩
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have := ((e.trans φ).toHomotopyEquiv).simplyConnectedSpace
  have h : (Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)) = 1 :=
    (FundamentalGroup.torusEquiv (1 : Circle) 1).symm.injective (Subsingleton.elim _ _)
  simp at h

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]

/-- A side of a torus level does not kill the torus. -/
theorem exists_circleMap_no_lift (o : Canon.ManifoldOrientation (𝓡 3) N) {g : N → ℝ}
    (hgs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hgr : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0) (hP : IsPathConnected {x | 0 ≤ g x})
    (e : Circle × Circle ≃ₜ {x // g x = 0}) :
    ∃ G : C({x // 0 ≤ g x}, Circle), ¬ ∃ θ : {x // g x = 0} → ℝ, Continuous θ ∧
      ∀ x, Circle.exp (θ x) = G (zerosToNonneg g x) := by
  have hside : Canon.Chartwise.IsCompactSide g :=
    ⟨hgs, hgr, (isClosed_le continuous_const hgs.continuous).isCompact⟩
  have : ConnectedSpace {x // g x = 0} := e.surjective.connectedSpace e.continuous
  have hz : IsPreconnected {x | g x = 0} :=
    (isConnected_iff_connectedSpace.2 ‹_›).isPreconnected
  obtain ⟨G, hG, hno⟩ := hside.exists_circleMap_no_lift_edge o hP.isConnected
    ⟨_, (e (1, 1)).2⟩ fun x hx => by
      rw [hz.connectedComponentIn (show x ∈ {x | g x = 0} from hx)]
      exact isEmpty_homeomorph_sphere e
  refine ⟨⟨_, continuousOn_iff_continuous_domRestrict.1 hG⟩, fun ⟨θ, hθ, hθG⟩ => hno ?_⟩
  classical
  refine ⟨fun x => if hx : g x = 0 then θ ⟨x, hx⟩ else 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine hθ.congr fun x => ?_
    simp [Set.domRestrict, show g x.1 = 0 from x.2]
  · simp only [dif_pos hx]
    exact hθG ⟨x, hx⟩

/-- A free splitting of genus one has torus coordinates whose axes bound singular discs in the
two sides. -/
theorem exists_planeCover_discs [SimplyConnectedSpace N]
    (o : Canon.ManifoldOrientation (𝓡 3) N) (hh : IsFreeSplitting h) (hg : HasGenus h 1) :
    ∃ f : PlaneCover h,
      (∃ D : ℂ → N, ContinuousOn D (closedBall 0 1) ∧ MapsTo D (closedBall 0 1) {x | 0 ≤ h x} ∧
        ∀ t : I, D (Complex.exp ((2 * π * t : ℝ) * Complex.I)) = f.toFun (t, 0)) ∧
      ∃ D : ℂ → N, ContinuousOn D (closedBall 0 1) ∧ MapsTo D (closedBall 0 1) {x | h x ≤ 0} ∧
        ∀ t : I, D (Complex.exp ((2 * π * t : ℝ) * Complex.I)) = f.toFun (0, t) := by
  obtain ⟨f⟩ := nonempty_planeCover o hh.contMDiff hh.regular hg
  obtain ⟨m⟩ := Canon.Chartwise.nonempty_levelModel o hh.contMDiff hh.regular
  obtain ⟨e⟩ := nonempty_torus_homeomorph hg
  have hzeros : IsPathConnected {x | h x = 0} := by
    have : PathConnectedSpace {x // h x = 0} := e.surjective.pathConnectedSpace e.continuous
    exact isPathConnected_iff_pathConnectedSpace.2 this
  have hnice : ∀ x : N, ∀ O ∈ 𝓝 x,
      ∃ U : Set N, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ SimplyConnectedSpace U := fun x O hO => by
    obtain ⟨U, hUO, hU, hx, hs⟩ := Canon.exists_isOpen_isSimplyConnected_subset (𝓡 3) x O hO
    exact ⟨U, hU, hx, hUO, hs.simplyConnectedSpace⟩
  -- neither side kills the torus
  have hι : f.lattice (zerosToNonneg h) ≠ 1 := by
    obtain ⟨G, hG⟩ := exists_circleMap_no_lift o hh.contMDiff hh.regular
      hh.isPathConnected_nonneg e
    exact f.lattice_ne_one _ G hG
  have hκ : f.lattice (zerosToNonpos h) ≠ 1 := by
    let flip : {x // h x = 0} ≃ₜ {x // -h x = 0} :=
      Homeomorph.setCongr (s := {x | h x = 0}) (t := {x | -h x = 0})
        (Set.ext fun x => neg_eq_zero.symm)
    obtain ⟨G, hG⟩ := exists_circleMap_no_lift o (g := fun x => -h x) hh.contMDiff.neg
      (fun x hx => by
        rw [show (fun x => -h x) = -h from rfl, mfderiv_neg]
        exact fun h0 => hh.regular x (neg_eq_zero.1 hx) (neg_eq_zero.1 h0))
      (by simpa using hh.isPathConnected_nonpos) (e.trans flip)
    refine f.lattice_ne_one _ (G.comp ⟨fun x => ⟨x.1, neg_nonneg.2 x.2⟩, by fun_prop⟩) ?_
    rintro ⟨θ, hθ, hθG⟩
    exact hG ⟨θ ∘ flip.symm, hθ.comp flip.symm.continuous, fun x => hθG (flip.symm x)⟩
  have := hh.isFreeGroup_nonneg (zerosToNonneg h (f.proj 0))
  have := hh.isFreeGroup_nonpos (zerosToNonpos h (f.proj 0))
  obtain ⟨L, hL₁, hL₂⟩ := exists_linearEquiv_killing (f.lattice (zerosToNonneg h))
    (f.lattice (zerosToNonpos h)) (fun A _ φ ψ hφψ =>
      eq_one_of_agree_on_zeros hnice m.isOpenEmbedding hh.contMDiff.continuous m.pos_iff
        m.zero_iff m.zeros_subset hzeros hh.isPathConnected_nonneg hh.isPathConnected_nonpos
        (f.proj 0) φ ψ (MonoidHom.ext fun z => by
          obtain ⟨a, rfl⟩ := f.exists_lattice_eq z
          exact DFunLike.congr_fun hφψ a)) hι hκ
  refine ⟨f.reparametrise L, ?_, ?_⟩
  · obtain ⟨D, hD, hDm, hDe⟩ := exists_disc_of_gridLoop (C := {x | 0 ≤ h x}) _ _ _ (L (1, 0)) hL₁
    refine ⟨D, hD, hDm, fun t => (hDe t).trans ?_⟩
    show f.toFun _ = f.toFun (latticeEquiv L _)
    congr 1
    show _ = latticeExtend _ _
    rw [latticeExtend_apply]
    simp
  · obtain ⟨D, hD, hDm, hDe⟩ := exists_disc_of_gridLoop (C := {x | h x ≤ 0}) _ _ _ (L (0, 1)) hL₂
    refine ⟨D, hD, hDm, fun t => (hDe t).trans ?_⟩
    show f.toFun _ = f.toFun (latticeEquiv L _)
    congr 1
    show _ = latticeExtend _ _
    rw [latticeExtend_apply]
    simp

end WaldhausenSphere
