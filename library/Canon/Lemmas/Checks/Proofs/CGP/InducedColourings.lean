/-
The colourings of a surgery link that come from classes of the surgered manifold.
-/
import Canon.Lemmas.CGP.SurgeryClass
import Canon.Lemmas.Checks.Proofs.CGP.PresentationColouring
import Canon.Lemmas.Checks.Proofs.CGP.TubeMeridian

/-!
# Colourings of a surgery link and the linking matrix

The source describes the classes of a manifold `M` obtained by surgery on a framed link `L` of the
3-sphere by their colourings of `L`: the map that sends a class to the colouring it induces is
injective, and its image consists of the colourings killed by the linking matrix.  This is proved
here for `CGP.IsPresentationColouring`, the relation between a class and the colouring it induces,
and the empty ribbon graph.  With the framings of the annuli other than those of the surgery, or
with components directed otherwise in the drawing than in the link, it would fail.

## Main results

* `Checks.PresentationColouring.isMeridian_tube`: the meridians of the tube of the surgery are
  meridians of the annuli of the drawing.
* `Checks.PresentationColouring.existsUnique_class_iff`: the induced colourings are the solutions
  of the linear system of the linking matrix, and each is induced by one class only.
-/

open AlgebraicTopology RibbonGraphB CategoryTheory MonoidalCategory Set Metric CGP
open scoped Manifold ContDiff

noncomputable section

namespace Checks.PresentationColouring

universe u

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {G : Type} [AddCommGroup G] {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin Λ.graph.ribbons}
  {T : InManifold C o}

/-- A point of the drawing of a surgery presentation of the empty graph is a point of the link. -/
theorem exists_eq_of_mem_support (hP : IsSurgeryPresentation Tb φ Λ κ T) (hT : T.support = ∅)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ Λ.support) : ∃ i t, sphereChart q = L i t := by
  by_contra hne
  push Not at hne
  have hqL : ∀ i s, q ≠ Λ.strand (κ i) s := by
    rintro i s rfl
    obtain ⟨-, -, ε, hε, hA⟩ := hP.2.2.1 i
    have h1 := hA s 0 ⟨le_rfl, zero_le_one⟩
    simp only [zero_mul, zero_smul, add_zero, Complex.ofReal_zero] at h1
    exact hne i _ (h1.trans (Tb.core' i _))
  have hmem : φ (sphereChart q) ∈ T.support := by
    rw [T.support_eq_figure]
    change _ ∈ Sigma.fst '' T.figure.1 ∪ ⋃ w ∈ T.figure.2, range w.1
    rw [hP.2.2.2, Figure.image_fst_union_iUnion_range]
    refine ⟨q, ?_, rfl⟩
    rw [Λ.support_eq_figure] at hq
    exact hq.imp (fun ⟨z, hz, e⟩ => ⟨z, ⟨hz, fun i s => e ▸ hqL i s⟩, e⟩) id
  rw [hT] at hmem
  exact hmem

/-- Every ribbon of the drawing of a surgery presentation of the empty graph is one of the annuli
over the link. -/
theorem exists_eq_of_support_eq_empty (hP : IsSurgeryPresentation Tb φ Λ κ T)
    (hT : T.support = ∅) (ρ : Fin Λ.graph.ribbons) : ∃ i, κ i = ρ := by
  have hmem : Λ.strand ρ 0 ∈ Λ.support :=
    Or.inl (mem_iUnion.2 ⟨ρ, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  obtain ⟨i, t, hit⟩ := exists_eq_of_mem_support hP hT hmem
  obtain ⟨ha, -, ε, hε, hA⟩ := hP.2.2.1 i
  have h1 := hA (t / (2 * Real.pi)) 0 ⟨le_rfl, zero_le_one⟩
  have h2 : 2 * Real.pi * (t / (2 * Real.pi)) = t := by field_simp
  simp only [zero_mul, zero_smul, add_zero, Complex.ofReal_zero, h2] at h1
  rw [Tb.core' i, ← hit] at h1
  have h3 := sphereChart_injective h1
  have hper := (Λ.annular_periodic (κ i) ha).1.sub_int_mul_eq (x := t / (2 * Real.pi))
    ⌊t / (2 * Real.pi)⌋
  rw [mul_one, h3] at hper
  exact ⟨i, (Λ.strand_injective (κ i) ρ _ 0
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ ⟨le_rfl, zero_le_one⟩ hper).1⟩

/-- **The meridians of the tube.**  For a surgery presentation of the empty graph, the boundary of
the disc of the tube over the point of parameter `0` of a component, run through counterclockwise,
is a meridian of the annulus over this component. -/
theorem isMeridian_tube (hP : IsSurgeryPresentation Tb φ Λ κ T) (hT : T.support = ∅) (i : Fin n)
    {m : C(Circle, ↥((sphereGraph Λ).support)ᶜ)}
    (hm : ∀ z : Circle, (m z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = Tb i (0, (z : ℂ))) :
    (sphereGraph Λ).IsMeridian ((sphereDrawing Λ).edge (κ i)) m := by
  refine TubeMeridian.isMeridian_of_tube hP.1.2.1
    (fun q hq => exists_eq_of_mem_support hP hT hq) (fun s => ?_) hm
  obtain ⟨-, hdir, ε, hε, hA⟩ := hP.2.2.1 i
  have h1 := hA s 0 ⟨le_rfl, zero_le_one⟩
  simp only [zero_mul, zero_smul, add_zero, Complex.ofReal_zero] at h1
  rw [h1, hdir, outward, if_pos rfl, one_mul]
  exact Tb.core' i _

/-- The value of the class on the image of a meridian of the tube is the colour of the annulus over
the component, for the colouring induced by the class. -/
theorem evalLoop_tube {w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1} {g : Fin Λ.graph.ribbons → G}
    (h : IsPresentationColouring Tb φ Λ κ T w g) (hT : T.support = ∅) (i : Fin n)
    (μ : C(Circle, ↥(T.support)ᶜ)) (hμ : ∀ z : Circle, (μ z : M) = φ (Tb i (0, (z : ℂ)))) :
    singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) w = g (κ i) := by
  have hmem : ∀ z : Circle, Tb i (0, (z : ℂ)) ∈ ((sphereGraph Λ).support)ᶜ := by
    intro z hz
    rw [sphereGraph_support] at hz
    obtain ⟨q, hq, hqz⟩ := hz
    obtain ⟨j, t, hjt⟩ := exists_eq_of_mem_support h.1 hT hq
    exact (L.mem_complement _).1 (Tb.mem_complement i 0 z.coe_ne_zero) j t
      (hjt.symm.trans hqz)
  let m : C(Circle, ↥((sphereGraph Λ).support)ᶜ) := ⟨fun z => ⟨Tb i (0, (z : ℂ)), hmem z⟩,
    Continuous.subtype_mk ((Tb.contMDiff i).continuous.comp
      (continuous_const.prodMk continuous_subtype_val)) _⟩
  exact (isPresentationColouring_iff_isMeridian h.1 w g).1 h (κ i) m
    (isMeridian_tube h.1 hT i fun _ => rfl) μ hμ

/-- A class of the surgered manifold is determined by its values on the images of the meridians of
the tube. -/
theorem class_ext (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ)
    {c c' : singularCohomologyB ℤ M G 1}
    (h : ∀ (i : Fin n) (μ : C(Circle, M)), (∀ z : Circle, μ z = φ (Tb i (0, (z : ℂ)))) →
      singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) c =
        singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ) c') : c = c' := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : PathConnectedSpace L.complement := isPathConnected_iff_pathConnectedSpace.1
    (Manifold3.isPathConnected_complement_of_tube Tb)
  have := hφ.1
  have hM : PathConnectedSpace M := hφ.isOrientedDehnSurgery.pathConnectedSpace
  obtain ⟨-, -, _, r, s, he, -, -, hhs, hho, hcov, hdet, hglue, -, -⟩ := id hφ
  let f : C(L.complement, M) := ⟨fun y => φ y, he.continuous⟩
  let y₀ : L.complement := Classical.arbitrary _
  let P : ∀ i, Path (Tb.basePoint i) y₀ := fun i => PathConnectedSpace.somePath _ _
  refine (singularCohomologyOneEquivHom ℤ M G (f y₀)).injective ?_
  let χ : singularCohomologyB ℤ M G 1 → FundamentalGroup M (f y₀) →* Multiplicative G := fun c =>
    AddMonoidHom.toMultiplicativeRight (singularCohomologyOneEquivHom ℤ M G (f y₀) c)
  suffices hψ : χ c / χ c' = 1 from
    AddMonoidHom.ext fun a => DFunLike.congr_fun (div_eq_one.1 hψ) a.toMul
  refine MonoidHom.ext fun a => ?_
  have hbij := fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  obtain ⟨y, rfl⟩ := Manifold3.SurgeryData.map_surjective_of_pathConnectedSpace he.isEmbedding hhs
    hbij hcov hdet hglue y₀ a
  refine Tb.eq_one_of_forall_torusLoop ((χ c / χ c').comp (FundamentalGroup.map f y₀)) P
    (fun i => ?_) y
  obtain ⟨ℓ, hℓ, hℓ'⟩ := Tb.exists_meridianCurve i
  have hr := ((FundamentalGroup.representsLoop_mulEquivOfPath_iff (P i)).2
    (FundamentalGroup.representsLoop_fromPath _ ℓ hℓ')).map f
  have h1 := h i (f.comp ℓ) fun z => congrArg φ (hℓ z)
  rw [Manifold3.evalLoop_circleLoop_eq_of_representsLoop _ hr,
    Manifold3.evalLoop_circleLoop_eq_of_representsLoop _ hr] at h1
  exact div_eq_one.2 (congrArg Multiplicative.ofAdd h1)

/-- **Classes and colourings.**  Let the framed link `L` of the 3-sphere be a surgery presentation
of `M`, without a ribbon graph.  A colouring of `L` is induced by a class of `H¹(M; G)` exactly when
the linking matrix of `L` kills it, and then by one class only. -/
theorem existsUnique_class_iff (hP : IsSurgeryPresentation Tb φ Λ κ T)
    (hT : T.support = ∅) (g : Fin Λ.graph.ribbons → G) :
    (∃! w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1, IsPresentationColouring Tb φ Λ κ T w g) ↔
      ∀ j, ∑ i, L.linkingMatrix (fun i => (Tb.corePair i).sphereLinkingNumber 0 1) j i •
        g (κ i) = 0 := by
  let a : C(↥(T.support)ᶜ, M) := ⟨_, continuous_subtype_val⟩
  let b : C(M, ↥(T.support)ᶜ) := ⟨fun x => ⟨x, by simp [hT]⟩, by fun_prop⟩
  have hab : b.comp a = ContinuousMap.id _ := rfl
  have hval : ∀ (w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1),
      IsPresentationColouring Tb φ Λ κ T w g → ∀ (i : Fin n) (μ : C(Circle, M)),
        (∀ z : Circle, μ z = φ (Tb i (0, (z : ℂ)))) →
          singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop μ)
            (singularCohomologyB.map ℤ G 1 b w) = g (κ i) := by
    intro w hw i μ hμ
    rw [singularCohomologyB.evalLoop_map]
    exact evalLoop_tube hw hT i (b.comp μ) hμ
  constructor
  · rintro ⟨w, hw, -⟩ j
    exact hP.1.sum_linkingMatrix_zsmul_eq_zero _ (fun i => g (κ i)) (hval w hw) j
  · intro hg
    obtain ⟨c, hc⟩ := hP.1.exists_class_of_sum_linkingMatrix_eq_zero (fun i => g (κ i)) hg
    obtain ⟨g', hg', -⟩ := existsUnique_isPresentationColouring hP
      (singularCohomologyB.map ℤ G 1 a c)
    have hba : ∀ w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1,
        singularCohomologyB.map ℤ G 1 a (singularCohomologyB.map ℤ G 1 b w) = w := by
      intro w
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, hab, singularCohomologyB.map_id]
      rfl
    have hgg : g' = g := by
      refine funext fun ρ => ?_
      obtain ⟨i, rfl⟩ := exists_eq_of_support_eq_empty hP hT ρ
      obtain ⟨ℓ, hℓ, -⟩ := Tb.exists_meridianCurve i
      let f : C(L.complement, M) := ⟨fun y => φ y, hP.1.continuousOn.domRestrict⟩
      rw [← hc i (f.comp ℓ) fun z => congrArg φ (hℓ z), ← evalLoop_tube hg' hT i
        (b.comp (f.comp ℓ)) fun z => congrArg φ (hℓ z), singularCohomologyB.evalLoop_map]
      rfl
    subst hgg
    refine ⟨_, hg', fun w hw => ?_⟩
    rw [← hba w]
    refine congrArg _ (class_ext hP.1 fun i μ hμ => ?_)
    rw [hval w hw i μ hμ, hc i μ hμ]

end Checks.PresentationColouring
