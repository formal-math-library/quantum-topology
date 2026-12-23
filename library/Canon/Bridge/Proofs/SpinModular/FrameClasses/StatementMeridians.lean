import Canon.Bridge.Proofs.Braid.LabelledClosure
import Canon.Bridge.Proofs.SpinModular.FrameClasses.StatementCohomology
import Canon.Lemmas.Braid.ClosureFraming

/-!
# Structures and their values on the meridians

On a presentation of a closed connected oriented manifold, generalised spin structures correspond
by their values on the positive meridians to the solutions of the linking equations, spin
structures to the characteristic sublinks, and every solution of the homogeneous equations is the
family of values of a class in first cohomology.

## Main results

* `SpinModular.existsUnique_meridianValues`
* `SpinModular.prod_zpow_meridianValues`
* `SpinModular.existsUnique_structure_meridianValues`
* `SpinModular.characteristicSublinks`
* `SpinModular.exists_hom_meridianClassValues`
-/

noncomputable section

open Module Set Function Metric
open scoped Manifold ContDiff

universe w

namespace SpinModular

open Canon
open Canon.Skein.FrameParity (E3)
open Canon.SpatialFramedLink

variable {m : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- A framed link of the sphere is isotopic to one in space with the same framing numbers and the
same linking matrix. -/
theorem exists_spatialLink
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ∃ (L₀ : Knot.Link (𝓡 3) E3 m) (v : Fin m → ℝ → E3)
      (hv : ∀ i, IsFraming (L₀.toPeriodOne.curve i) (v i)),
      L.toLink.IsotopicB L₀.toSphere ∧
        (∀ i, (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink).framingNumber i = L.framing i) ∧
        L.toLink.linkingMatrix L.framing =
          (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink).linkingMatrix := by
  obtain ⟨n, w, e, hcl⟩ := L.exists_isFramedClosure
  obtain ⟨L₀, v, hv, -, hiso, -, -, hfr⟩ := hcl.exists_isLabelledClosure
  refine ⟨L₀, v, hv, hiso, hfr, Eq.trans ?_ ((Knot.Link.linkingMatrix_toSphere_ofPeriodOne
    (⟨L₀.toPeriodOne, v, hv⟩ : SpatialFramedLink) (Equiv.refl (Fin m))).trans
      (Matrix.submatrix_id_id _))⟩
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp only [Knot.Link.linkingMatrix, Matrix.of_apply, if_true]
    exact (hfr i).symm
  · simp only [Knot.Link.linkingMatrix, Matrix.of_apply, if_neg hij]
    exact (hiso.sphereLinkingNumber_eq i j).trans (congrArg
      (fun K => Knot.Link.sphereLinkingNumber (Knot.Link.toSphere K) i j)
      (Knot.Link.ofPeriodOne_toPeriodOne L₀).symm)

/-- Linking equations in multiplicative and in additive notation. -/
theorem prod_zpow_eq_iff {ι : Type*} [Fintype ι] {G : Type*} [CommGroup G] (l : ι → ℤ)
    (d : ι → G) (a : ℤ) (c : G) :
    ∏ j, d j ^ l j = c ^ a ↔ ∑ j, l j • Additive.ofMul (d j) = a • Additive.ofMul c := by
  rw [← Additive.ofMul.injective.eq_iff, ofMul_prod, ofMul_zpow]
  exact iff_of_eq (congrArg (· = _) (Finset.sum_congr rfl fun j _ => ofMul_zpow _ _))

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {T : Knot.Tube L.toLink} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

section Structure

variable {G : Type w} [CommGroup G] {c : G} {p₀ : Manifold.OrientedFrameBundle o}

/-- Every structure has exactly one family of values on the meridians. -/
theorem existsUnique_meridianValues (h : Kirby.IsSurgeryExterior L T M o g) (hc : c * c = 1)
    (s : Manifold.GeneralisedSpinStructure o p₀ c) :
    ∃! d : Fin m → G, ∀ i, s.IsMeridianValue g T i (d i) := by
  obtain ⟨L₀, v, hv, hiso, hfr, -⟩ := exists_spatialLink L
  obtain ⟨τ, ψ, σ, hτ, hg, hiff⟩ := exists_gluing_isMeridianValue_iff.{w} h hiso hfr
  set F : SpatialFramedLink := ⟨L₀.toPeriodOne, v, hv⟩
  obtain ⟨u, ⟨hu, -⟩, -⟩ := existsUnique_surgeryValues (F := F) (ofMul_add_self hc)
    (apply_planeTurn s) hτ hg
  refine ⟨fun i => (u i).toMul, (hiff hc p₀ s _).2 hu, fun d hd => funext fun i => ?_⟩
  have h1 := (hasSurgeryValues_iff (F := F) (ofMul_add_self hc) (apply_planeTurn s) hg).1
    ((hiff hc p₀ s d).1 hd)
  have h2 := (hasSurgeryValues_iff (F := F) (ofMul_add_self hc) (apply_planeTurn s) hg).1 hu
  exact congrArg Additive.toMul
    (congrFun ((existsUnique_linkingValues hg.tubes _).unique h1 h2) i)

/-- The values on the meridians solve the linking equations. -/
theorem prod_zpow_meridianValues (h : Kirby.IsSurgeryExterior L T M o g) (hc : c * c = 1)
    (s : Manifold.GeneralisedSpinStructure o p₀ c) {d : Fin m → G}
    (hd : ∀ i, s.IsMeridianValue g T i (d i)) (i : Fin m) :
    ∏ j, d j ^ L.toLink.linkingMatrix L.framing i j =
      c ^ L.toLink.linkingMatrix L.framing i i := by
  obtain ⟨L₀, v, hv, hiso, hfr, hmat⟩ := exists_spatialLink L
  obtain ⟨τ, ψ, σ, hτ, hg, hiff⟩ := exists_gluing_isMeridianValue_iff.{w} h hiso hfr
  set F : SpatialFramedLink := ⟨L₀.toPeriodOne, v, hv⟩
  have hca := ofMul_add_self hc
  have hs := apply_planeTurn s
  obtain ⟨u, ⟨hu, hlu⟩, -⟩ := existsUnique_surgeryValues (F := F) hca hs hτ hg
  obtain rfl : Additive.ofMul ∘ d = u := (existsUnique_linkingValues hg.tubes _).unique
    ((hasSurgeryValues_iff (F := F) hca hs hg).1 ((hiff hc p₀ s d).1 hd))
    ((hasSurgeryValues_iff (F := F) hca hs hg).1 hu)
  rw [prod_zpow_eq_iff, hmat]
  exact hlu i

/-- Every solution of the linking equations is the family of values of exactly one structure. -/
theorem existsUnique_structure_meridianValues (h : Kirby.IsSurgeryExterior L T M o g)
    (hc : c * c = 1) (d : Fin m → G)
    (hd : ∀ i, ∏ j, d j ^ L.toLink.linkingMatrix L.framing i j =
      c ^ L.toLink.linkingMatrix L.framing i i) :
    ∃! s : Manifold.GeneralisedSpinStructure o p₀ c, ∀ i, s.IsMeridianValue g T i (d i) := by
  obtain ⟨L₀, v, hv, hiso, hfr, hmat⟩ := exists_spatialLink L
  obtain ⟨τ, ψ, σ, hτ, hg, hiff⟩ := exists_gluing_isMeridianValue_iff.{w} h hiso hfr
  set F : SpatialFramedLink := ⟨L₀.toPeriodOne, v, hv⟩
  obtain ⟨s, ⟨hs, hsv⟩, huniq⟩ := existsUnique_class_surgeryValues (F := F) (o := o.toOther)
    (ofMul_add_self hc) hτ hg (v := Additive.ofMul ∘ d) fun i => by
      rw [← hmat]
      exact (prod_zpow_eq_iff _ _ _ _).1 (hd i)
  refine ⟨(structureEquiv p₀).symm ⟨s, hs⟩, (hiff hc p₀ _ d).2 ?_, fun t ht =>
    (structureEquiv p₀).injective ?_⟩
  · convert hsv using 1
    exact congrArg Subtype.val ((structureEquiv p₀).apply_symm_apply ⟨s, hs⟩)
  · rw [Equiv.apply_symm_apply]
    exact Subtype.ext (huniq _ ⟨(structureEquiv p₀ t).2, (hiff hc p₀ t d).1 ht⟩)

end Structure

section Spin

variable {p₀ : Manifold.OrientedFrameBundle o}

/-- Sublinks as families of signs solve the linking equations exactly when they are
characteristic. -/
theorem prod_sign_zpow_eq_iff (l : Fin m → ℤ) (C : Finset (Fin m)) (a : ℤ) :
    (∏ j, (if j ∈ C then (-1 : ℤˣ) else 1) ^ l j = (-1) ^ a) ↔
      ∑ j ∈ C, l j ≡ a [ZMOD 2] := by
  have h : ∑ j, l j • Additive.ofMul (if j ∈ C then (-1 : ℤˣ) else 1) =
      (∑ j ∈ C, l j) • Additive.ofMul (-1 : ℤˣ) := by
    rw [Finset.sum_smul, ← Fintype.sum_ite_mem C]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have ho : orderOf (-1 : ℤˣ) = 2 := orderOf_eq_prime (by decide) (by decide)
  rw [prod_zpow_eq_iff, h, ← ofMul_zpow, ← ofMul_zpow, Additive.ofMul.injective.eq_iff,
    zpow_eq_zpow_iff_modEq, ho]
  rfl

/-- **Spin structures are characteristic sublinks.**  On a presentation a spin structure differs
from that of the sphere on the meridians of exactly one characteristic sublink, and every
characteristic sublink is that of exactly one spin structure. -/
theorem characteristicSublinks (h : Kirby.IsSurgeryExterior L T M o g) :
    (∀ σ : Manifold.SpinStructureB o p₀, ∃! C : Finset (Fin m),
      (∀ i, ∑ j ∈ C, L.toLink.linkingMatrix L.framing i j ≡
        L.toLink.linkingMatrix L.framing i i [ZMOD 2]) ∧
      ∀ i, Manifold.GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) σ g T i
        (if i ∈ C then -1 else 1)) ∧
    ∀ C : Finset (Fin m),
      (∀ i, ∑ j ∈ C, L.toLink.linkingMatrix L.framing i j ≡
        L.toLink.linkingMatrix L.framing i i [ZMOD 2]) →
        ∃! σ : Manifold.SpinStructureB o p₀,
          ∀ i, Manifold.GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) σ g T i
            (if i ∈ C then -1 else 1) := by
  refine ⟨fun σ => ?_, fun C hC => existsUnique_structure_meridianValues h (by decide) _
    fun i => (prod_sign_zpow_eq_iff _ C _).2 (hC i)⟩
  obtain ⟨d, hd, huniq⟩ := existsUnique_meridianValues (c := (-1 : ℤˣ)) h (by decide) σ
  have hC : (fun i => if i ∈ Finset.univ.filter (d · = -1) then (-1 : ℤˣ) else 1) = d := by
    funext i
    rcases Int.units_eq_one_or (d i) with hi | hi <;> simp [hi]
  refine ⟨Finset.univ.filter (d · = -1), ⟨fun i => (prod_sign_zpow_eq_iff _ _ _).1 ?_,
    fun i => (congrFun hC i).symm ▸ hd i⟩, fun C hC' => ?_⟩
  · refine Eq.trans ?_ (prod_zpow_meridianValues h (by decide) σ hd i)
    exact Finset.prod_congr rfl fun j _ => by rw [← congrFun hC j]
  · rw [← huniq _ hC'.2]
    ext i
    simp

end Spin

/-- A solution of the homogeneous linking equations is the family of values on the meridians of
some homomorphism. -/
theorem exists_hom_meridianClassValues (h : Kirby.IsSurgeryExterior L T M o g) (x₀ : M)
    {G : Type w} [CommGroup G] {d : Fin m → G}
    (hd : ∀ i, ∏ j, d j ^ L.toLink.linkingMatrix L.framing i j = 1) :
    ∃ η : FundamentalGroup M x₀ →* G, ∀ i, Kirby.IsMeridianClassValue η g T i (d i) := by
  obtain ⟨L₀, v, hv, hiso, hfr, hmat⟩ := exists_spatialLink L
  obtain ⟨τ, ψ, σ, hτ, hg, hiff⟩ := exists_gluing_isMeridianClassValue_iff.{w} h hiso hfr
  set F : SpatialFramedLink := ⟨L₀.toPeriodOne, v, hv⟩
  obtain ⟨s, ⟨hs, hsv⟩, -⟩ := existsUnique_class_surgeryValues (F := F) (o := o.toOther)
    (c := (0 : Additive G)) (add_zero 0) hτ hg (v := Additive.ofMul ∘ d) fun i => by
      rw [← hmat, ← ofMul_one]
      refine (prod_zpow_eq_iff _ d _ 1).1 ?_
      rw [one_zpow, hd i]
  obtain ⟨η, rfl, -⟩ := existsUnique_cohomologyClass (F := F) hτ hg x₀ hs
  exact ⟨η, (hiff x₀ η d).2 hsv⟩

end SpinModular

end
