/-
Orbits of the arcs of a connected smooth group are irreducible.
-/
import Canon.ClassicalLanglands.GrassmannianOrbit
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Translation
import Canon.Lemmas.ClassicalLanglands.Convolution.Reduced.ArcDomain
import Canon.Lemmas.ClassicalLanglands.Convolution.Reduced.Dense
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Points

/-!
# Irreducibility

For `G = Spec H` smooth and integral the `k`-points of `L⁺G` form an irreducible space for the
Zariski topology, hence so do their images: the orbit of `t^l` in `Gr`, and the part of `Gr ×̃ Gr`
over two orbits, which is swept out by two copies of `L⁺G`.

## Main results

* `AlgebraicGeometry.isIrreducible_univ_arcPoints`: irreducibility of `L⁺G(k)`.
* `HopfAlgebra.BorelTorus.isIrreducible_arcOrbit`: of an orbit.
* `HopfAlgebra.BorelTorus.isIrreducible_twistedLocus_arcOrbit`: of the part over two orbits.
-/

noncomputable section

universe u

open CategoryTheory Opposite Topology

attribute [local instance] AlgebraicGeometry.zariskiTopologyPoints

namespace AlgebraicGeometry

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]

/-- For a smooth integral group the `k`-points of its arc group form an irreducible space. -/
theorem isIrreducible_univ_arcPoints [IsDomain H] [Algebra.Smooth k H] :
    IsIrreducible (Set.univ :
      Set ((arcGroupFunctor k H ⋙ forget GrpCat).obj (CommAlgCat.of k k))) := by
  refine ⟨⟨(1 : ArcGroup k H k), trivial⟩,
    isPreirreducible_iff_isClosed_union_isClosed.2 fun z₁ z₂ h₁ h₂ h ↦ ?_⟩
  let T₀ : CommAlgCat.{u} k := CommAlgCat.of k (ArcCoordinateRing k H)
  let g₀ : ArcGroup k H T₀ := HopfAlgebra.Points.ofAlgHom k H (ArcCoordinateRing.universalArc k H)
  obtain ⟨Z₁, hZ₁, rfl⟩ := isClosed_zariskiTopologyPoints_iff.1 h₁
  obtain ⟨Z₂, hZ₂, rfl⟩ := isClosed_zariskiTopologyPoints_iff.1 h₂
  obtain ⟨I₁, hI₁⟩ := hZ₁ T₀ g₀
  obtain ⟨I₂, hI₂⟩ := hZ₂ T₀ g₀
  have hψ : ∀ ψ : ArcCoordinateRing k H →ₐ[k] k,
      (∀ a ∈ I₁, ψ a = 0) ∨ (∀ a ∈ I₂, ψ a = 0) := fun ψ ↦
    (h (Set.mem_univ ((arcGroupFunctor k H ⋙ forget GrpCat).map
      (CommAlgCat.ofHom ψ : T₀ ⟶ CommAlgCat.of k k) g₀))).imp (hI₁ _ _).1 (hI₂ _ _).1
  have hzero : (∀ a ∈ I₁, a = 0) ∨ (∀ a ∈ I₂, a = 0) := by
    by_contra hne
    push Not at hne
    obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hne
    have hab : a * b = 0 := ArcCoordinateRing.eq_zero_of_forall_arc fun ψ ↦ by
      rcases hψ ψ with h | h
      · rw [map_mul, h a ha, zero_mul]
      · rw [map_mul, h b hb, mul_zero]
    exact (ArcCoordinateRing.eq_zero_or_eq_zero_of_mul_eq_zero hab).elim ha' hb'
  have hmem : ∀ {Z : Subfunctor (arcGroupFunctor k H ⋙ forget GrpCat)} {I : Ideal T₀},
      (∀ (S : CommAlgCat.{u} k) (φ : T₀ ⟶ S),
        (arcGroupFunctor k H ⋙ forget GrpCat).map φ g₀ ∈ Z.obj S ↔ ∀ a ∈ I, φ.hom a = 0) →
      (∀ a ∈ I, a = 0) → Set.univ ⊆ Z.obj (CommAlgCat.of k k) := by
    intro Z I hI hI0 g _
    obtain ⟨θ, hθ⟩ :=
      ArcCoordinateRing.exists_mapAlgHom_universalArc (g : ArcGroup k H k).val.ofConv
    have e : (arcGroupFunctor k H ⋙ forget GrpCat).map
        (CommAlgCat.ofHom θ : T₀ ⟶ CommAlgCat.of k k) g₀ = g :=
      Units.ext (WithConv.ofConv_injective hθ)
    rw [← e]
    exact (hI _ _).2 fun a ha ↦ by rw [hI0 a ha, map_zero]
  exact hzero.imp (hmem hI₁) (hmem hI₂)

/-- The class of a pair of arcs translated by two loops over the ground ring. -/
def arcPairPoint (g g' : LoopGroup k H k) (R : CommAlgCat.{u} k) (a c : ArcGroup k H R) :
    (twistedSquare k H).obj R :=
  loopPair (ArcGroup.toLoopGroup k H R a * constantLoop k H R g)
    (loopQuotientPoint k H R (ArcGroup.toLoopGroup k H R c * constantLoop k H R g'))

omit [IsAlgClosed k] in
/-- The translate of an arc commutes with base change. -/
theorem loopBaseChange_arc_mul_constantLoop (g : LoopGroup k H k) {R S : CommAlgCat.{u} k}
    (φ : R ⟶ S) (a : ArcGroup k H R) :
    loopBaseChange φ (ArcGroup.toLoopGroup k H R a * constantLoop k H R g) =
      ArcGroup.toLoopGroup k H S ((arcGroupFunctor k H).map φ a) * constantLoop k H S g :=
  (map_mul _ _ _).trans (congrArg₂ (· * ·) (loopGroupFunctor_map_toLoopGroup k H φ a)
    (map_constantLoop k H φ g))

omit [IsAlgClosed k] in
/-- The class of a pair of translated arcs commutes with base change. -/
theorem map_arcPairPoint (g g' : LoopGroup k H k) {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (a c : ArcGroup k H R) :
    (twistedSquare k H).map φ (arcPairPoint g g' R a c) =
      arcPairPoint g g' S ((arcGroupFunctor k H).map φ a) ((arcGroupFunctor k H).map φ c) := by
  rw [arcPairPoint, map_loopPair, loopQuotientPoint_baseChange,
    loopBaseChange_arc_mul_constantLoop, loopBaseChange_arc_mul_constantLoop]
  rfl

omit [IsAlgClosed k] in
/-- The image of an arc over the ground ring commutes with base change. -/
theorem map_map_constantHom_arc {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (a : ArcGroup k H k) :
    ((arcGroupFunctor k H).map φ).hom (((arcGroupFunctor k H).map (constantHom k R)).hom a) =
      ((arcGroupFunctor k H).map (constantHom k S)).hom a := by
  rw [show constantHom k S = constantHom k R ≫ φ from CommAlgCat.hom_ext (Subsingleton.elim _ _),
    Functor.map_comp]
  rfl

omit [IsAlgClosed k] in
/-- Over the ground ring an arc is its own image. -/
theorem map_constantHom_arc_self (a : ArcGroup k H k) :
    ((arcGroupFunctor k H).map (constantHom k (CommAlgCat.of k k))).hom a = a := by
  rw [show constantHom k (CommAlgCat.of k k) = 𝟙 (CommAlgCat.of k k) from
    CommAlgCat.hom_ext (Subsingleton.elim _ _)]
  exact congrArg (fun f => f.hom a) ((arcGroupFunctor k H).map_id (CommAlgCat.of k k))

omit [IsAlgClosed k] in
/-- The class of a pair of translated arcs is continuous in the second arc. -/
theorem continuous_arcPairPoint_right (g g' : LoopGroup k H k) (a : ArcGroup k H k) :
    Continuous[zariskiTopologyPoints (arcGroupFunctor k H ⋙ forget GrpCat),
      zariskiTopologyPoints (twistedSquare k H)]
      (fun c : (arcGroupFunctor k H ⋙ forget GrpCat).obj (CommAlgCat.of k k) ↦
        arcPairPoint g g' (CommAlgCat.of k k) a c) := by
  have h := continuous_zariskiTopologyPoints (k := k)
    (F := arcGroupFunctor k H ⋙ forget GrpCat) (G := twistedSquare k H)
    (fun R c ↦ arcPairPoint g g' R (((arcGroupFunctor k H).map (constantHom k R)).hom a) c)
    (fun {R S} φ c ↦ ((map_arcPairPoint g g' φ _ c).trans (congrArg
      (fun b ↦ arcPairPoint g g' S b (((arcGroupFunctor k H).map φ).hom c))
      (map_map_constantHom_arc φ a))).symm)
  rwa [map_constantHom_arc_self] at h

omit [IsAlgClosed k] in
/-- The class of a pair of translated arcs is continuous in the first arc. -/
theorem continuous_arcPairPoint_left (g g' : LoopGroup k H k) (c : ArcGroup k H k) :
    Continuous[zariskiTopologyPoints (arcGroupFunctor k H ⋙ forget GrpCat),
      zariskiTopologyPoints (twistedSquare k H)]
      (fun a : (arcGroupFunctor k H ⋙ forget GrpCat).obj (CommAlgCat.of k k) ↦
        arcPairPoint g g' (CommAlgCat.of k k) a c) := by
  have h := continuous_zariskiTopologyPoints (k := k)
    (F := arcGroupFunctor k H ⋙ forget GrpCat) (G := twistedSquare k H)
    (fun R a ↦ arcPairPoint g g' R a (((arcGroupFunctor k H).map (constantHom k R)).hom c))
    (fun {R S} φ a ↦ ((map_arcPairPoint g g' φ a _).trans (congrArg
      (fun b ↦ arcPairPoint g g' S (((arcGroupFunctor k H).map φ).hom a) b)
      (map_map_constantHom_arc φ c))).symm)
  rwa [map_constantHom_arc_self] at h

/-- The classes of the pairs of translated arcs form an irreducible set. -/
theorem isIrreducible_range_arcPairPoint [IsDomain H] [Algebra.Smooth k H]
    (g g' : LoopGroup k H k) :
    IsIrreducible (Set.range fun p : ArcGroup k H k × ArcGroup k H k ↦
      arcPairPoint g g' (CommAlgCat.of k k) p.1 p.2) := by
  have hirr := isIrreducible_univ_arcPoints (k := k) (H := H)
  refine ⟨Set.range_nonempty _, isPreirreducible_iff_isClosed_union_isClosed.2
    fun z₁ z₂ h₁ h₂ h ↦ ?_⟩
  let A : Set ((twistedSquare k H).obj (CommAlgCat.of k k)) →
      Set ((arcGroupFunctor k H ⋙ forget GrpCat).obj (CommAlgCat.of k k)) :=
    fun z ↦ ⋂ c : ArcGroup k H k, (fun a ↦ arcPairPoint g g' (CommAlgCat.of k k) a c) ⁻¹' z
  have hA : ∀ z, IsClosed z → IsClosed (A z) := fun z hz ↦
    isClosed_iInter fun c ↦ hz.preimage (continuous_arcPairPoint_left g g' c)
  have hcov : Set.univ ⊆ A z₁ ∪ A z₂ := fun a _ ↦ by
    refine (isPreirreducible_iff_isClosed_union_isClosed.1 hirr.2 _ _
      (h₁.preimage (continuous_arcPairPoint_right g g' a))
      (h₂.preimage (continuous_arcPairPoint_right g g' a)) fun c _ ↦ h ⟨(a, c), rfl⟩).imp
        (fun h' ↦ Set.mem_iInter.2 fun c ↦ ?_) fun h' ↦ Set.mem_iInter.2 fun c ↦ ?_
    · exact h' trivial
    · exact h' trivial
  exact (isPreirreducible_iff_isClosed_union_isClosed.1 hirr.2 _ _ (hA _ h₁) (hA _ h₂) hcov).imp
    (fun h' ↦ Set.range_subset_iff.2 fun p ↦ Set.mem_iInter.1 (h' (Set.mem_univ p.1)) p.2)
    fun h' ↦ Set.range_subset_iff.2 fun p ↦ Set.mem_iInter.1 (h' (Set.mem_univ p.1)) p.2

end AlgebraicGeometry

namespace HopfAlgebra.BorelTorus

open AlgebraicGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)
  [IsDomain H] [Algebra.Smooth k H]

/-- An orbit of arcs is irreducible. -/
theorem isIrreducible_arcOrbit (l : X →+ ℤ) : IsIrreducible (P.arcOrbit l) := by
  have h := continuous_zariskiTopologyPoints (k := k)
    (F := arcGroupFunctor k H ⋙ forget GrpCat) (G := loopQuotient k H)
    (fun R a ↦ loopQuotientPoint k H R
      (ArcGroup.toLoopGroup k H R a * constantLoop k H R (P.loopPoint l)))
    (fun {R S} φ a ↦ by
      rw [loopQuotientPoint_baseChange]
      exact congrArg (loopQuotientPoint k H S)
        (loopBaseChange_arc_mul_constantLoop (P.loopPoint l) φ a).symm)
  rw [constantLoop_self] at h
  convert (isIrreducible_univ_arcPoints (k := k) (H := H)).image _ h.continuousOn
  exact Set.image_univ.symm

omit [IsDomain H] [Algebra.Smooth k H] in
/-- The part of `Gr ×̃ Gr` over two orbits consists of the classes of the pairs of translated
arcs. -/
theorem twistedLocus_arcOrbit_eq_range (l m : X →+ ℤ) :
    twistedLocus k H (P.arcOrbit l) (P.arcOrbit m) =
      Set.range fun p : ArcGroup k H k × ArcGroup k H k ↦
        arcPairPoint (P.loopPoint l) (P.loopPoint m) (CommAlgCat.of k k) p.1 p.2 := by
  ext q
  constructor
  · rintro ⟨g, x, ⟨a, ha⟩, ⟨c, hc⟩, rfl⟩
    obtain ⟨b, hb⟩ := loopQuotientPoint_ground_eq_iff.1 ha
    refine ⟨(a, b * c), ?_⟩
    have hg : g = ArcGroup.toLoopGroup k H k a * P.loopPoint l * ArcGroup.toLoopGroup k H k b := by
      rw [hb, mul_inv_cancel_left]
    dsimp only
    rw [arcPairPoint, constantLoop_self, constantLoop_self, hg, ← loopPair_point,
      loopPair_mul_arc, ← hc, loopSMul_point, ← mul_assoc, ← map_mul]
  · rintro ⟨⟨a, c⟩, rfl⟩
    refine ⟨_, _, ⟨a, rfl⟩, ⟨c, rfl⟩, ?_⟩
    dsimp only
    rw [arcPairPoint, constantLoop_self, constantLoop_self, loopPair_point]

/-- The part of `Gr ×̃ Gr` over two orbits is irreducible. -/
theorem isIrreducible_twistedLocus_arcOrbit (l m : X →+ ℤ) :
    IsIrreducible (twistedLocus k H (P.arcOrbit l) (P.arcOrbit m)) := by
  rw [twistedLocus_arcOrbit_eq_range]
  exact isIrreducible_range_arcPairPoint _ _

end HopfAlgebra.BorelTorus
