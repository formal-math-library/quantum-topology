/-
The classes of loops of fibres on a boundary torus.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.SeifertBand
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.SeifertSlopes
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.SlopeClass
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.TorusFreeLoop
import Canon.Manifold3.SlopeDistance

/-!
# The classes of loops of fibres on a boundary torus

The curves of one of several boundary tori of a toral piece have distinct classes.  In coordinates
in which the fibres of the torus are the circles `{u} × S¹` every embedded loop in a fibre has, up
to sign, the class of one primitive vector.

## Main results

* `Manifold3.CyclicSurgery.torusClassHom_injective_of_boundaryTori`
* `Manifold3.CyclicSurgery.exists_fibreSlope`
* `Manifold3.CyclicSurgery.natAbs_det_eq_one_of_hom`: a class crossed once completes the fibre to
  a basis.
-/

open Set Topology Function
open FundamentalGroup (map mapOfEq circleClass fundamentalGroupMulEquivOfPath)
open NormalSurfaces.TorusUniqueness (IsToralPiece)

noncomputable section

namespace Manifold3.CyclicSurgery

variable {X : Type} [TopologicalSpace X]

/-- The class of a vector is the image of its class in the torus. -/
theorem torusClassHom_ofAdd (τ : C(Circle × Circle, X)) (v : ℤ × ℤ) :
    torusClassHom τ (Multiplicative.ofAdd v) = map τ (1, 1) (slopeClass v) :=
  rfl

/-- The curves of one of the boundary tori of a toral piece have distinct classes. -/
theorem torusClassHom_injective_of_boundaryTori {P : Type} [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace 3) P] {k : ℕ} (hP : IsToralPiece P) (T : BoundaryTori P k)
    (i : Fin k) : Injective (torusClassHom ⟨T.torus i, (T.isEmbedding i).continuous⟩) := by
  classical
  have := hP.isOrientableManifold.1.t2Space
  have hbd := manifoldBoundary_eq_iUnion hP T
  let e : C(Circle × Circle, Canon.manifoldBoundary 3 P) :=
    ⟨fun x => ⟨T.torus i x, hbd.symm.subset (mem_iUnion.2 ⟨i, mem_range_self x⟩)⟩,
      (T.isEmbedding i).continuous.subtype_mk _⟩
  -- the component retracts the boundary onto the torus
  let Z : Set (Canon.manifoldBoundary 3 P) := Subtype.val ⁻¹' range (T.torus i)
  have hZ : IsClopen Z := by
    refine ⟨(isCompact_range (T.isEmbedding i).continuous).isClosed.preimage
      continuous_subtype_val, ?_⟩
    rw [show Z = (Subtype.val ⁻¹' ⋃ l ∈ ({i}ᶜ : Set (Fin k)), range (T.torus l))ᶜ from by
      ext ⟨y, hy⟩
      constructor
      · intro hyi hyl
        obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 hyl
        exact disjoint_left.1 (T.disjoint hl) hyl hyi
      · intro hy'
        obtain ⟨l, hl⟩ := mem_iUnion.1 (hbd.subset hy)
        by_cases h : l = i
        · subst h
          exact hl
        · exact absurd (mem_iUnion₂.2 ⟨l, h, hl⟩) hy']
    exact (((toFinite _).isCompact_biUnion fun l _ =>
      isCompact_range (T.isEmbedding l).continuous).isClosed.preimage
        continuous_subtype_val).isOpen_compl
  let r : Canon.manifoldBoundary 3 P → Circle × Circle := fun y =>
    if h : y ∈ Z then (T.isEmbedding i).toHomeomorph.symm ⟨y.1, h⟩ else (1, 1)
  have hr : Continuous r := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ Z
    · refine ContinuousOn.continuousAt ?_ (hZ.2.mem_nhds hy)
      refine continuousOn_iff_continuous_domRestrict.2 (Continuous.congr
        ((T.isEmbedding i).toHomeomorph.symm.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun z => z.2)) fun z => ?_)
      show (T.isEmbedding i).toHomeomorph.symm _ = r z.1
      simp only [r]
      rw [dif_pos z.2]
      rfl
    · refine ContinuousAt.congr (f := fun _ => (1, 1)) continuousAt_const ?_
      filter_upwards [hZ.1.isOpen_compl.mem_nhds hy] with z hz
      show (1, 1) = r z
      simp only [r]
      rw [dif_neg hz]
  have hre : (⟨r, hr⟩ : C(_, _)).comp e = ContinuousMap.id _ := ContinuousMap.ext fun x => by
    show r (e x) = x
    rw [show r (e x) = _ from dif_pos (show e x ∈ Z from mem_range_self x)]
    exact (T.isEmbedding i).toHomeomorph.symm_apply_apply x
  intro a b hab
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective a
  obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective b
  have he : ∀ p, map (⟨T.torus i, (T.isEmbedding i).continuous⟩ : C(Circle × Circle, P)) (1, 1) p =
      map (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 P, P)) (e (1, 1))
        (map e (1, 1) p) := fun p =>
    FundamentalGroup.map_comp_apply
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 P, P)) e _ p
  rw [torusClassHom_ofAdd, torusClassHom_ofAdd, he, he] at hab
  have h := FundamentalGroup.map_injective_of_comp_eq_id e _ hre _ (hP.isPi1Injective _ hab)
  unfold slopeClass at h
  have h' := (FundamentalGroup.torusEquiv (1 : Circle) 1).symm.injective h
  rw [Prod.mk.injEq] at h'
  exact congrArg _ (Prod.ext (Multiplicative.ofAdd.injective h'.1)
    (Multiplicative.ofAdd.injective h'.2))

/-- A homomorphism from the vectors to the integers is linear. -/
theorem exists_linear_eq (ψ : Multiplicative (ℤ × ℤ) →* Multiplicative ℤ) :
    ∃ a b : ℤ, ∀ v : ℤ × ℤ, (ψ (Multiplicative.ofAdd v)).toAdd = v.1 * a + v.2 * b := by
  refine ⟨(ψ (Multiplicative.ofAdd (1, 0))).toAdd, (ψ (Multiplicative.ofAdd (0, 1))).toAdd,
    fun v => ?_⟩
  conv_lhs => rw [show v = v.1 • ((1, 0) : ℤ × ℤ) + v.2 • ((0, 1) : ℤ × ℤ) by ext <;> simp]
  rw [ofAdd_add, ofAdd_zsmul, ofAdd_zsmul, map_mul, map_zpow, map_zpow, toAdd_mul, toAdd_zpow,
    toAdd_zpow, smul_eq_mul, smul_eq_mul]

/-- A vector counted once completes a primitive vector counted zero times to a basis. -/
theorem natAbs_det_eq_one_of_hom (ψ : Multiplicative (ℤ × ℤ) →* Multiplicative ℤ) {v w : ℤ × ℤ}
    (hv : IsCoprime v.1 v.2) (h0 : ψ (Multiplicative.ofAdd v) = 1)
    (h1 : ψ (Multiplicative.ofAdd w) = Multiplicative.ofAdd 1) : slopeDistance v w = 1 := by
  obtain ⟨a, b, hψ⟩ := exists_linear_eq ψ
  obtain ⟨x, y, hxy⟩ := hv
  have e0 : v.1 * a + v.2 * b = 0 := by rw [← hψ, h0, toAdd_one]
  have e1 : w.1 * a + w.2 * b = 1 := by rw [← hψ, h1, toAdd_ofAdd]
  refine Int.natAbs_of_isUnit (IsUnit.of_mul_eq_one (x * b - y * a) ?_)
  linear_combination hxy + (x * v.1 + y * v.2) * e1 - (x * w.1 + y * w.2) * e0

/-- **The vector of the fibre.** In coordinates `e` of the torus in which the fibres are the
circles `{u} × S¹`, every embedded loop in a fibre has up to sign the class of one primitive
vector, whatever path leads to it. -/
theorem exists_fibreSlope (e : Circle × Circle ≃ₜ Circle × Circle) :
    ∃ v : ℤ × ℤ, IsCoprime v.1 v.2 ∧ ∀ c : C(Circle, Circle × Circle),
      (∀ θ, (c θ).1 = (c 1).1) → Injective (fun θ => (c θ).2) →
      ∀ ρ : Path ((1 : Circle), (1 : Circle)) (e (c 1)), ∃ ε : ℤ, ε.natAbs = 1 ∧
        fundamentalGroupMulEquivOfPath ρ (slopeClass (ε • v)) =
          circleClass ((e : C(Circle × Circle, Circle × Circle)).comp c) := by
  set es : C(Circle × Circle, Circle × Circle) :=
    (e.symm : C(Circle × Circle, Circle × Circle))
  obtain ⟨g₀, hg₁, hg₂⟩ := Torus.exists_winding_eq (es (1, 1)) 0 1
  obtain ⟨G, hG⟩ := (FundamentalGroup.map_homeomorph_bijective e.symm (1, 1)).2 g₀
  obtain ⟨v, rfl⟩ := exists_slopeClass_eq G
  let ψ : Multiplicative (ℤ × ℤ) →* Multiplicative ℤ :=
    ((Circle.fundamentalGroupEquiv _).toMonoidHom.comp
      ((map ContinuousMap.snd (es (1, 1))).comp (map es (1, 1)))).comp
        (torusClassHom (ContinuousMap.id (Circle × Circle)))
  have hmapid : ∀ z, torusClassHom (ContinuousMap.id (Circle × Circle)) (Multiplicative.ofAdd z) =
      slopeClass z := fun z => (torusClassHom_ofAdd _ z).trans (FundamentalGroup.map_id_apply _ _)
  obtain ⟨a, b, hab⟩ := exists_linear_eq ψ
  have hv : v.1 * a + v.2 * b = 1 := by
    rw [← hab]
    show (Circle.fundamentalGroupEquiv _ (map ContinuousMap.snd _ (map es (1, 1)
      (torusClassHom (ContinuousMap.id (Circle × Circle)) (Multiplicative.ofAdd v))))).toAdd = 1
    rw [hmapid]
    exact congrArg Multiplicative.toAdd ((congrArg _ (congrArg _ hG)).trans hg₂)
  refine ⟨v, ⟨a, b, by linarith⟩, fun c hc1 hc2 ρ => ?_⟩
  set ec := (e : C(Circle × Circle, Circle × Circle)).comp c
  set g := (fundamentalGroupMulEquivOfPath ρ).symm (circleClass ec) with hg
  have hrep : FundamentalGroup.RepresentsLoop g ec := ⟨ρ, MulEquiv.apply_symm_apply _ _⟩
  have h := hrep.map es
  rw [show es.comp ec = c from ContinuousMap.ext fun θ => e.symm_apply_apply (c θ)] at h
  obtain ⟨h1, h2⟩ := (Torus.representsLoop_iff _ _).1 h
  have hd1 : Torus.loopClass c 0 = 0 := by
    show Circle.degree (ContinuousMap.fst.comp c) = 0
    rw [show ContinuousMap.fst.comp c = ContinuousMap.const Circle (c 1).1 from
      ContinuousMap.ext hc1, Circle.degree_const]
  refine ⟨Torus.loopClass c 1, ?_, ?_⟩
  · show (Circle.degree (ContinuousMap.snd.comp c)).natAbs = 1
    rcases Circle.degree_eq_one_or_neg_one_of_injective (ContinuousMap.snd.comp c) hc2 with e' | e'
    <;> rw [e'] <;> rfl
  rw [← MulEquiv.eq_symm_apply, ← hg]
  refine ((FundamentalGroup.map_homeomorph_bijective e.symm (1, 1)).1 ?_)
  rw [slopeClass_zsmul, map_zpow, hG]
  refine Torus.eq_of_winding_eq ?_ ?_
  · let χ := (Circle.fundamentalGroupEquiv (es (1, 1)).1).toMonoidHom.comp
      (map ContinuousMap.fst (es (1, 1)))
    show χ _ = χ _
    rw [map_zpow, show χ g₀ = _ from hg₁, ← ofAdd_zsmul, smul_zero]
    exact ((congrArg _ hd1).symm.trans h1.symm).trans rfl
  · let χ := (Circle.fundamentalGroupEquiv (es (1, 1)).2).toMonoidHom.comp
      (map ContinuousMap.snd (es (1, 1)))
    show χ _ = χ _
    rw [map_zpow, show χ g₀ = _ from hg₂, ← ofAdd_zsmul, smul_eq_mul, mul_one]
    exact h2.symm

end Manifold3.CyclicSurgery
