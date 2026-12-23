import Canon.HomologyCylinder.Surface
import Canon.Lemmas.AlgebraicTopology.CupIntersection
import Canon.Lemmas.FurtherTheory.BoundaryStabilizer
import Canon.Lemmas.HomologyCylinder.BoundaryPowers
import Canon.Lemmas.HomologyCylinder.BoundaryTwist
import Canon.Lemmas.HomologyCylinder.DiscTwist
import Canon.Lemmas.HomologyCylinder.HoledTorusExample
import Canon.Lemmas.HomologyCylinder.HoledTorusTwist
import Canon.Lemmas.HomologyCylinder.JohnsonExamples
import Canon.Lemmas.HomologyCylinder.JohnsonHom
import Canon.Lemmas.GroupTheory.LieClassEquiv
import Canon.Lemmas.HomologyCylinder.SurfaceIntersection
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.HomologyCylinder.Stallings
import Canon.Lemmas.HomologyCylinder.SurfaceTop
import Canon.Lemmas.TopManifold.RelativeFundamentalClassInterval
import Canon.Lemmas.Surface.BoundaryOrientation
import Canon.Lemmas.Surface.DiscClassification
import Canon.Lemmas.Manifold.HomologyIntersectionForm
import Canon.Lemmas.Surface.TypeGenus
import Canon.Lemmas.Topology.AlexanderTrick
import Canon.Surface.Homeotopy

/-!
# Tests for the surface with one boundary circle

The disc and the holed torus are surfaces with one boundary circle; the genus is determined by
the space, the fundamental class is not zero, and the homeomorphisms fixing the circle preserve
it.  Isotopic homeomorphisms act alike on the fundamental group.  The Johnson homomorphism of an
automorphism `σ` of a nilpotent quotient is read from `σ(x) x⁻¹`, exists exactly when `σ` is
trivial one step down, and has one tensor in each basis, with the sign of commutators of paths.
-/

noncomputable section

namespace Surface.OneBoundary.Sanity

open CategoryTheory AlgebraicTopology TopManifold Set
open scoped TensorProduct commutatorElement

variable {g : ℕ} (S : OneBoundary g)

/-! ### The surface -/

/-- The disc is a surface of genus `0` with trivial fundamental group. -/
theorem exists_disc :
    ∃ S : OneBoundary 0, ∀ x : FundamentalGroup S.carrier S.basepoint, x = 1 := by
  obtain ⟨d, hd⟩ := HomologyCylinder.Disc.exists_generator
  refine ⟨HomologyCylinder.Disc.surface d hd, fun x => ?_⟩
  have : ContractibleSpace HomologyCylinder.Disc.D2 :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have : Subsingleton (Path.Homotopic.Quotient HomologyCylinder.Disc.east
      HomologyCylinder.Disc.east) := inferInstance
  exact @Subsingleton.elim (Path.Homotopic.Quotient HomologyCylinder.Disc.east
    HomologyCylinder.Disc.east) this x _

/-- The holed torus is a surface of genus `1`, and its fundamental group maps onto `ℤ`. -/
theorem exists_holedTorus : ∃ S : OneBoundary 1,
    ∃ f : FundamentalGroup S.carrier S.basepoint →* Multiplicative ℤ, Function.Surjective f :=
  HomologyCylinder.HoledTorus.exists_oneBoundary

/-- The space is a compact connected surface of genus `g` with one boundary circle. -/
theorem isOfType_carrier :
    IsOfType S.carrier g 1 0 ∧ CompactSpace S.carrier ∧ ConnectedSpace S.carrier :=
  ⟨S.isOfType, S.isOfType.compactSpace, S.isOfType.connectedSpace⟩

/-- Homeomorphic surfaces have the same genus. -/
theorem genus_unique {g' : ℕ} (S' : OneBoundary g') (e : S.carrier ≃ₜ S'.carrier) : g = g' :=
  S.isOfType.genus_unique (S'.isOfType.of_homeomorph e.symm)

/-- The base point is on the boundary circle. -/
theorem basepoint_mem_boundary : S.basepoint ∈ manifoldBoundary 2 S.carrier :=
  S.basepoint_mem

/-- The fundamental class restricts to a generator at every interior point, and is not zero. -/
theorem fundamentalClass_ne_zero : S.fundamentalClass ≠ 0 := by
  intro h0
  obtain ⟨μ, hμ⟩ := S.exists_orientation
  obtain ⟨x, hx⟩ := S.exists_notMem_boundary
  obtain ⟨Φ, hΦ⟩ := S.isTopologicalManifold.exists_halfSpace_chart x
  obtain ⟨e, he⟩ := exists_chart_compl_boundary (n := 2) S.isClosed_boundary ⟨x, hx⟩ ⟨Φ, hΦ⟩
  refine LocalOrientation.val_ne_zero e he (μ.toFun ⟨x, hx⟩)
    ((relativeHomology.bijective_map_val_compl_singleton ℤ S.isClosed_boundary ⟨x, hx⟩
      isClosed_singleton 2).1 ?_)
  refine Eq.trans ?_ (map_zero _).symm
  refine (hμ ⟨x, hx⟩).symm.trans ?_
  rw [h0]
  exact map_zero _

/-! ### Homeomorphisms fixing the circle -/

/-- A member of the group fixes the circle and keeps the fundamental class. -/
theorem homeoGroup_spec (φ : S.homeoGroup) :
    (∀ x ∈ manifoldBoundary 2 S.carrier, (φ : S.carrier ≃ₜ S.carrier) x = x) ∧
      ∃ h, (S.relMap ((φ : S.carrier ≃ₜ S.carrier) : C(S.carrier, S.carrier)) h).hom
        S.fundamentalClass = S.fundamentalClass :=
  ⟨fun x hx => φ.2.1 x hx, _, φ.2.2⟩

/-- Every homeomorphism fixing the circle pointwise preserves the orientation: the connecting map
to the circle is injective on `H₂(Σ, ∂Σ)`. -/
theorem mem_homeoGroup_iff (φ : S.carrier ≃ₜ S.carrier) :
    φ ∈ S.homeoGroup ↔ ∀ x ∈ manifoldBoundary 2 S.carrier, φ x = x := by
  refine ⟨fun h x hx => h.1 x hx, fun h => ⟨h, ?_⟩⟩
  exact relativeHomology.map_apply_eq_self_of_eqOn
    ((subsingleton_homology_univ_iff 2).2 S.subsingleton_homology_two) _ _
    (fun x hx => h x hx) S.fundamentalClass

/-- A twist of the disc is a member other than the identity, with trivial mapping class. -/
theorem exists_twist_disc : ∃ S : OneBoundary 0, ∃ φ : S.homeoGroup,
    (φ : S.carrier ≃ₜ S.carrier) ≠ 1 ∧ (QuotientGroup.mk φ : S.MappingClassGroup) = 1 := by
  obtain ⟨d, hd⟩ := HomologyCylinder.Disc.exists_generator
  refine ⟨HomologyCylinder.Disc.surface d hd,
    ⟨_, HomologyCylinder.Disc.twist_mem_homeoGroup d hd Real.pi⟩,
    HomologyCylinder.Disc.twist_pi_ne_one, ?_⟩
  exact (QuotientGroup.eq_one_iff _).2 (HomologyCylinder.Disc.isotopicThrough_twist d hd Real.pi)

/-- The half turn of the disc keeps the class and is no member, as it moves the circle. -/
theorem exists_notMem_homeoGroup : ∃ S : OneBoundary 0, ∃ (φ : S.carrier ≃ₜ S.carrier)
    (h : MapsTo (φ : C(S.carrier, S.carrier)) S.boundary S.boundary),
    (S.relMap (φ : C(S.carrier, S.carrier)) h).hom S.fundamentalClass = S.fundamentalClass ∧
      φ ∉ S.homeoGroup := by
  obtain ⟨d, hd⟩ := HomologyCylinder.Disc.exists_generator
  exact ⟨HomologyCylinder.Disc.surface d hd, HomologyCylinder.Disc.halfTurn, _,
    HomologyCylinder.Disc.relMap_halfTurn d hd,
    fun h => HomologyCylinder.Disc.halfTurn_east (h.1 _ HomologyCylinder.Disc.east_mem)⟩

/-- Mapping classes are equal exactly for homeomorphisms isotopic relative to the circle. -/
theorem mk_eq_mk_iff (φ ψ : S.homeoGroup) :
    (QuotientGroup.mk φ : S.MappingClassGroup) = QuotientGroup.mk ψ ↔
      Homeomorph.IsotopicThrough S.homeoGroup (φ : S.carrier ≃ₜ S.carrier) ψ :=
  Homeomorph.mk_eq_mk_iff_isotopicThrough

/-- In genus `0` the mapping class group is trivial (the Alexander trick). -/
theorem subsingleton_mappingClassGroup : ∀ S : OneBoundary 0, Subsingleton S.MappingClassGroup := by
  intro S
  obtain ⟨e⟩ := S.isOfType.nonempty_homeomorph_closedBall
  have hb : ∀ x, x ∈ manifoldBoundary 2 S.carrier ↔ ‖(e x : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    fun x => (Set.ext_iff.1 ((TopManifold.preimage_boundary (n := 2) e).symm.trans
      (congrArg (e ⁻¹' ·) TopManifold.boundary_closedBall)) x :)
  have key : ∀ φ : S.homeoGroup, (QuotientGroup.mk φ : S.MappingClassGroup) = 1 := by
    intro φ
    obtain ⟨F, h0, h1, hF, hfix⟩ := Homeomorph.exists_isotopy_of_forall_norm_eq_one
      ((e.symm.trans (φ : S.carrier ≃ₜ S.carrier)).trans e) fun y hy => by
        have hm : e.symm y ∈ manifoldBoundary 2 S.carrier := (hb _).2 (by simpa using hy)
        simp [Homeomorph.trans_apply, (mem_homeoGroup_iff S _).1 φ.2 _ hm]
    rw [← QuotientGroup.mk_one, mk_eq_mk_iff]
    refine (Homeomorph.isotopicThrough_iff.2
      ⟨⟨fun p => e.symm (F (p.1, e p.2)), by fun_prop⟩, fun x => ?_, fun x => ?_,
        fun t => ⟨(e.trans (hF t).homeomorph).trans e.symm, ?_, fun x => rfl⟩⟩).symm
    · simp [h0]
    · simp [h1, Homeomorph.trans_apply]
    · refine (mem_homeoGroup_iff S _).2 fun x hx => ?_
      change e.symm (F (t, e x)) = x
      rw [hfix t (e x) ((hb x).1 hx), e.symm_apply_apply]
  refine ⟨fun a b => ?_⟩
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨f', rfl⟩ := QuotientGroup.mk_surjective b
  rw [key f, key f']

/-! ### The mapping class group of a smooth structure -/

section Smooth

open scoped Manifold

variable {g : ℕ} (S : OneBoundary g) [ChartedSpace (EuclideanHalfSpace 2) S.carrier]
  [IsManifold (𝓡∂ 2) 1 S.carrier] (o : Manifold.Orientation (𝓡∂ 2) S.carrier)

/-- For a smooth structure, the homeomorphisms fixing the boundary which preserve an orientation
in the sense of `Surface.homeoGroup` without marked points are members of the group. -/
theorem mem_surfaceHomeoGroup_iff (φ : S.carrier ≃ₜ S.carrier) :
    φ ∈ Surface.homeoGroup o (∅ : Set S.carrier) ↔
      φ ∈ S.homeoGroup ∧ o.HomeomorphPreserves o φ := by
  have hb : (𝓡∂ 2).boundary S.carrier = manifoldBoundary 2 S.carrier :=
    TopManifold.boundary_eq_modelBoundary.symm
  refine ⟨fun h => ⟨(mem_homeoGroup_iff S φ).2 fun x hx => h.2.1 x (hb.symm ▸ hx), h.1⟩,
    fun h => ⟨h.2, fun x hx => (mem_homeoGroup_iff S φ).1 h.1 x (hb ▸ hx), ?_⟩⟩
  exact Set.image_empty _

/-- The topological mapping class group of a smooth structure maps to that of the surface by
keeping representatives. -/
theorem exists_hom_homeoMod :
    ∃ F : Surface.HomeoMod o (∅ : Set S.carrier) →* S.MappingClassGroup,
      ∀ φ : Surface.homeoGroup o (∅ : Set S.carrier), F (QuotientGroup.mk φ) =
        QuotientGroup.mk (⟨φ, ((mem_surfaceHomeoGroup_iff S o φ).1 φ.2).1⟩ : S.homeoGroup) := by
  refine ⟨QuotientGroup.map _ _
    (Subgroup.inclusion fun φ hφ => ((mem_surfaceHomeoGroup_iff S o φ).1 hφ).1) fun φ hφ => ?_,
    fun φ => rfl⟩
  refine Homeomorph.mem_isotopicToOne.2 ?_
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hφ
  exact Homeomorph.isotopicThrough_iff.2 ⟨F, h0, h1, fun t => (hF t).imp fun k hk =>
    ⟨((mem_surfaceHomeoGroup_iff S o k).1 hk.1).1, hk.2⟩⟩

end Smooth

/-! ### The action on the fundamental group -/

/-- The action of a mapping class on the class of a loop is composition with a representative. -/
theorem piMap_mk (φ : S.homeoGroup) (γ : Path S.basepoint S.basepoint) :
    (S.piMap (QuotientGroup.mk φ)).1 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((γ.map (φ : S.carrier ≃ₜ S.carrier).continuous).cast
          (φ.2.1 S.basepoint S.basepoint_mem).symm
          (φ.2.1 S.basepoint S.basepoint_mem).symm)) :=
  S.loopMap_mk φ γ

/-- The action is natural for the Hurewicz map: on `H` it is the map induced by a
representative. -/
theorem homologyClass_piMap (φ : S.homeoGroup) (x : FundamentalGroup S.carrier S.basepoint) :
    S.homologyClass ((S.piMap (QuotientGroup.mk φ)).1 x) =
      ((singularHomologyB ℤ 1).map (TopCat.ofHom
        ((φ : S.carrier ≃ₜ S.carrier) : C(S.carrier, S.carrier)))).hom (S.homologyClass x) := by
  have h : ∀ (f : C(S.carrier, S.carrier)) (y : S.carrier) (hy : f S.basepoint = y),
      Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) y
          (Additive.ofMul (FundamentalGroup.mapOfEq f hy x)) =
        ((singularHomologyB ℤ 1).map (TopCat.ofHom f)).hom (S.homologyClass x) := by
    rintro f - rfl
    rw [FundamentalGroup.mapOfEq_rfl]
    exact (Hurewicz.loopClass_map (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)) f S.basepoint (Additive.ofMul x)).symm
  exact h _ _ (φ.2.1 S.basepoint S.basepoint_mem)

/-- A product acts by the composite, so the action is by automorphisms. -/
theorem piMap_mul (φ ψ : S.homeoGroup) (x : FundamentalGroup S.carrier S.basepoint) :
    (S.piMap (QuotientGroup.mk (φ * ψ))).1 x =
      (S.piMap (QuotientGroup.mk φ)).1 ((S.piMap (QuotientGroup.mk ψ)).1 x) :=
  DFunLike.congr_fun (S.loopMap_mul φ ψ) x

/-- The automorphisms of the stabiliser fix the class of every loop in the boundary. -/
theorem boundaryStabilizer_fixes (a : S.boundaryStabilizer) (γ : Path S.basepoint S.basepoint)
    (hγ : ∀ t, γ t ∈ S.boundary) :
    a.1 (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := by
  let δ : Path (⟨S.basepoint, S.basepoint_mem⟩ : S.boundary) ⟨S.basepoint, S.basepoint_mem⟩ :=
    { toFun := fun t => ⟨γ t, hγ t⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  exact (mem_fixingSubgroup_iff _).1 a.2 _
    ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ),
      congrArg FundamentalGroup.fromPath (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl))⟩

/-- The boundary loop of a surface of genus `1` is moved by some automorphism of `π`: the one
exchanging the two generators of a basis in which it is their commutator. -/
theorem exists_boundaryStabilizer_ne_top : ∃ S : OneBoundary 1, S.boundaryStabilizer ≠ ⊤ := by
  obtain ⟨S, -, -⟩ := exists_holedTorus
  obtain ⟨γ, hx, e, -, hrange, he⟩ := S.exists_boundaryBasis
  refine ⟨S, fun htop => ?_⟩
  let a : MulAut (FundamentalGroup S.carrier S.basepoint) :=
    (e.trans (FreeGroup.freeGroupCongr (Equiv.sumComm (Fin 1) (Fin 1)))).trans e.symm
  have h := congrArg e (boundaryStabilizer_fixes S ⟨a, htop ▸ Subgroup.mem_top _⟩
    ((FundamentalGroup.circleLoop γ).cast hx.symm hx.symm)
    fun t => hrange ▸ Set.mem_range_self _)
  simp only [a, MulEquiv.trans_apply, MulEquiv.apply_symm_apply, he] at h
  replace h := congrArg (FreeGroup.lift (Sum.elim
    (fun _ : Fin 1 => Equiv.swap (0 : Fin 3) 1) fun _ : Fin 1 => Equiv.swap 1 2)) h
  simp [surfaceRelator, commutatorElement_def] at h
  exact absurd h (by decide)

/-- For `g ≥ 1` the conjugation by a loop which runs once round the boundary is an element of the
stabiliser other than the identity. -/
theorem exists_conj_boundaryLoop_mem (hg : 1 ≤ g) :
    ∃ γ : Path S.basepoint S.basepoint, (∀ t, γ t ∈ S.boundary) ∧
      MulAut.conj (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ∈
        S.boundaryStabilizer ∧
      MulAut.conj (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ≠ 1 := by
  obtain ⟨γ, hx, e, hinj, hrange, he⟩ := S.exists_boundaryBasis
  obtain ⟨g, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  refine ⟨(FundamentalGroup.circleLoop γ).cast hx.symm hx.symm,
    fun t => hrange ▸ Set.mem_range_self _,
    S.mem_boundaryStabilizer_of_apply_eq hinj hrange hx
      (by rw [MulAut.conj_apply, mul_inv_cancel_right]), fun h => ?_⟩
  have h' := congrArg e (DFunLike.congr_fun h (e.symm (FreeGroup.of (Sum.inl 0))))
  rw [MulAut.conj_apply, MulAut.one_apply, map_mul, map_mul, map_inv, he,
    e.apply_symm_apply] at h'
  exact Surface.surfaceRelator_not_commute (mul_inv_eq_iff_eq_mul.1 h')

/-- On the holed torus the stabiliser is more than the identity. -/
theorem exists_boundaryStabilizer_ne_bot : ∃ S : OneBoundary 1, S.boundaryStabilizer ≠ ⊥ := by
  obtain ⟨S, -, -⟩ := exists_holedTorus
  obtain ⟨γ, -, hmem, hne⟩ := exists_conj_boundaryLoop_mem S le_rfl
  exact ⟨S, fun h => hne ((Subgroup.mem_bot).1 (h ▸ hmem))⟩

/-- The stabiliser fixes the boundary pointwise, not only as a set: on the holed torus an
automorphism which takes each class of the boundary to its inverse is outside it. -/
theorem exists_inverting_notMem_boundaryStabilizer : ∃ S : OneBoundary 1,
    ∃ a : MulAut (FundamentalGroup S.carrier S.basepoint),
      (∀ y : FundamentalGroup S.boundary ⟨S.basepoint, S.basepoint_mem⟩,
        a (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ _ y) =
          (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ _ y)⁻¹) ∧
      a ∉ S.boundaryStabilizer := by
  obtain ⟨S, -, -⟩ := exists_holedTorus
  obtain ⟨γ, hx, e, hinj, hrange, he⟩ := S.exists_boundaryBasis
  set l := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((FundamentalGroup.circleLoop γ).cast hx.symm hx.symm)) with hl
  let a : MulAut (FundamentalGroup S.carrier S.basepoint) :=
    (e.trans (FreeGroup.freeGroupCongr (Equiv.sumComm (Fin 1) (Fin 1)))).trans e.symm
  have hinv : a l = l⁻¹ := e.injective <| by
    simp only [a, MulEquiv.trans_apply, MulEquiv.apply_symm_apply, map_inv, he]
    simp [surfaceRelator, mul_assoc]
  refine ⟨S, a, fun y => ?_, fun hmem => ?_⟩
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (S.map_boundary_mem_zpowers hinj hrange hx y)
    rw [← hk, map_zpow, hinv, inv_zpow]
  · have h := boundaryStabilizer_fixes S ⟨a, hmem⟩
      ((FundamentalGroup.circleLoop γ).cast hx.symm hx.symm) fun t => hrange ▸ Set.mem_range_self _
    rw [hinv] at h
    replace h := congrArg (FreeGroup.lift (Sum.elim
      (fun _ : Fin 1 => Equiv.swap (0 : Fin 3) 1) fun _ : Fin 1 => Equiv.swap 1 2)) (congrArg e h)
    rw [map_inv, he] at h
    simp [surfaceRelator] at h
    exact absurd h (by decide)

/-! ### The stabiliser as `A₀(F)` -/

/-- Fixing the class of one loop which runs once round the circle, in either sense, is enough and
is necessary, whatever the parametrisation. -/
theorem mem_boundaryStabilizer_iff {γ : C(Circle, S.carrier)} (hinj : Function.Injective γ)
    (hrange : range γ = S.boundary) (hx : γ 1 = S.basepoint)
    (a : MulAut (FundamentalGroup S.carrier S.basepoint)) :
    a ∈ S.boundaryStabilizer ↔
      a (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((FundamentalGroup.circleLoop γ).cast hx.symm hx.symm))) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((FundamentalGroup.circleLoop γ).cast hx.symm hx.symm)) :=
  ⟨fun h => boundaryStabilizer_fixes S ⟨a, h⟩ _ fun _ => hrange ▸ Set.mem_range_self _,
    fun h => S.mem_boundaryStabilizer_of_apply_eq hinj hrange hx h⟩

/-- **The group `A₀(F)`.**  The fundamental group is free on `2g` generators `xᵢ`, `yᵢ` in which
the boundary loop is `[x₁, y₁] ⋯ [x_g, y_g]`, and then the stabiliser is exactly the group of the
automorphisms fixing this product. -/
theorem exists_map_boundaryStabilizer_eq :
    ∃ (γ : C(Circle, S.carrier)) (hx : γ 1 = S.basepoint)
      (e : FundamentalGroup S.carrier S.basepoint ≃* FreeGroup (Fin g ⊕ Fin g)),
      Function.Injective γ ∧ range γ = S.boundary ∧
      e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((FundamentalGroup.circleLoop γ).cast hx.symm hx.symm))) =
        (List.ofFn fun i : Fin g => ⁅FreeGroup.of (Sum.inl i : Fin g ⊕ Fin g),
          FreeGroup.of (Sum.inr i : Fin g ⊕ Fin g)⁆).prod ∧
      S.boundaryStabilizer.map (MulAut.congr e).toMonoidHom =
        MulAction.stabilizer (MulAut (FreeGroup (Fin g ⊕ Fin g)))
          (List.ofFn fun i : Fin g => ⁅FreeGroup.of (Sum.inl i : Fin g ⊕ Fin g),
            FreeGroup.of (Sum.inr i : Fin g ⊕ Fin g)⁆).prod := by
  obtain ⟨γ, hx, e, hinj, hrange, he⟩ := S.exists_boundaryBasis
  have hω : surfaceRelator g = (List.ofFn fun i : Fin g =>
      ⁅FreeGroup.of (Sum.inl i : Fin g ⊕ Fin g),
      FreeGroup.of (Sum.inr i : Fin g ⊕ Fin g)⁆).prod := by
    simp only [surfaceRelator, commutatorElement_def]
  refine ⟨γ, hx, e, hinj, hrange, he.trans hω, ?_⟩
  rw [← hω]
  ext a
  rw [Subgroup.mem_map_equiv, MulAction.mem_stabilizer_iff, MulAut.smul_def]
  refine (mem_boundaryStabilizer_iff S hinj hrange hx _).trans ?_
  change e.symm (a (e _)) = _ ↔ _
  rw [he, MulEquiv.symm_apply_eq, he]

/-- In genus `0` the group is trivial. -/
theorem boundaryStabilizer_genus_zero (S : OneBoundary 0) :
    S.boundaryStabilizer = ⊤ ∧ ∀ a : MulAut (FundamentalGroup S.carrier S.basepoint), a = 1 := by
  obtain ⟨-, -, e, -⟩ := S.exists_boundaryBasis
  have : Subsingleton (FundamentalGroup S.carrier S.basepoint) := e.toEquiv.subsingleton
  have h : ∀ a : MulAut (FundamentalGroup S.carrier S.basepoint), a = 1 := fun a =>
    MulEquiv.ext fun x => Subsingleton.elim _ _
  exact ⟨(Subgroup.eq_top_iff' _).2 fun a => (h a).symm ▸ one_mem _, h⟩

/-- The inner automorphisms in the stabiliser are the conjugations by the powers of the boundary
loop. -/
theorem conj_mem_boundaryStabilizer_iff (hg : 1 ≤ g) {γ : C(Circle, S.carrier)}
    (hinj : Function.Injective γ) (hrange : range γ = S.boundary) (hx : γ 1 = S.basepoint)
    (e : FundamentalGroup S.carrier S.basepoint ≃* FreeGroup (Fin g ⊕ Fin g))
    (he : e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((FundamentalGroup.circleLoop γ).cast hx.symm hx.symm))) = surfaceRelator g)
    (x : FundamentalGroup S.carrier S.basepoint) :
    MulAut.conj x ∈ S.boundaryStabilizer ↔
      x ∈ Subgroup.zpowers (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((FundamentalGroup.circleLoop γ).cast hx.symm hx.symm))) := by
  rw [mem_boundaryStabilizer_iff S hinj hrange hx, MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
  constructor
  · intro h
    have h' : Commute (e x) (surfaceRelator g) := he ▸ (show Commute _ _ from h).map e.toMonoidHom
    obtain ⟨k, hk⟩ :=
      FurtherTheory.BoundaryStabilizer.mem_zpowers_of_commute_surfaceRelator hg h'
    exact ⟨k, e.injective (by rw [← hk, map_zpow, he])⟩
  · rintro ⟨k, rfl⟩
    exact ((Commute.refl _).zpow_left k).eq

/-- Fixing the boundary up to conjugation, that is as a free loop, is not enough: on the holed
torus some conjugation is outside the stabiliser. -/
theorem exists_conj_notMem_boundaryStabilizer : ∃ S : OneBoundary 1,
    ∃ x : FundamentalGroup S.carrier S.basepoint, MulAut.conj x ∉ S.boundaryStabilizer := by
  obtain ⟨S, -, -⟩ := exists_holedTorus
  obtain ⟨γ, hx, e, hinj, hrange, he⟩ := S.exists_boundaryBasis
  refine ⟨S, e.symm (FreeGroup.of (Sum.inl 0)), fun h => ?_⟩
  obtain ⟨k, hk⟩ := (conj_mem_boundaryStabilizer_iff S le_rfl hinj hrange hx e he _).1 h
  refine surfaceRelator_not_commute (g := 0) ?_
  have h' := congrArg e hk
  simp only [map_zpow, he, e.apply_symm_apply] at h'
  exact h' ▸ (Commute.refl _).zpow_right k

/-- Fixing the boundary in homology is not enough. -/
theorem exists_fixes_abelianization_notMem_boundaryStabilizer : ∃ S : OneBoundary 1,
    ∃ a : MulAut (FundamentalGroup S.carrier S.basepoint),
      (∀ y : FundamentalGroup S.boundary ⟨S.basepoint, S.basepoint_mem⟩,
        Abelianization.of (a (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ _ y)) =
          Abelianization.of (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ _ y)) ∧
      a ∉ S.boundaryStabilizer := by
  obtain ⟨S, x, hx⟩ := exists_conj_notMem_boundaryStabilizer
  refine ⟨S, MulAut.conj x, fun y => ?_, hx⟩
  rw [MulAut.conj_apply, map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left]

/-- Fixing the boundary loop modulo the third term of the lower central series, the condition of
`A₀(F/F₂)`, is not enough. -/
theorem exists_fixes_mod_series_two_notMem_boundaryStabilizer : ∃ S : OneBoundary 1,
    ∃ a : MulAut (FundamentalGroup S.carrier S.basepoint),
      (∀ y : FundamentalGroup S.boundary ⟨S.basepoint, S.basepoint_mem⟩,
        (QuotientGroup.mk (a (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ _ y)) :
          FundamentalGroup S.carrier S.basepoint ⧸
            (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries 2) =
          QuotientGroup.mk (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ _ y)) ∧
      a ∉ S.boundaryStabilizer := by
  obtain ⟨S, -, -⟩ := exists_holedTorus
  obtain ⟨γ, hx, e, hinj, hrange, he⟩ := S.exists_boundaryBasis
  refine ⟨S, MulAut.conj (e.symm (FreeGroup.of (Sum.inl 0))), fun y => ?_, fun h => ?_⟩
  · suffices key : ∀ z w : FundamentalGroup S.carrier S.basepoint,
        w ∈ (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries 1 →
        (QuotientGroup.mk (MulAut.conj z w) : FundamentalGroup S.carrier S.basepoint ⧸
            (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries 2) =
          QuotientGroup.mk w by
      refine key _ _ ?_
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (S.map_boundary_mem_zpowers hinj hrange hx y)
      rw [← hk]
      refine zpow_mem ?_ k
      rw [← e.symm_apply_apply (FundamentalGroup.fromPath _), he, ← MulEquiv.coe_toMonoidHom,
        FurtherTheory.BoundaryStabilizer.map_surfaceRelator e.symm.toMonoidHom,
        Subgroup.top_lowerCentralSeries_one]
      exact list_prod_mem fun x hx => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    intro z w hw
    rw [eq_comm, QuotientGroup.eq, MulAut.conj_apply]
    have h2 : ⁅w⁻¹, z⁆ ∈
        (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries 2 :=
      Subgroup.commutator_mem_commutator (inv_mem hw) (Subgroup.mem_top _)
    convert h2 using 1
    rw [commutatorElement_def, inv_inv]
    group
  · obtain ⟨k, hk⟩ := (conj_mem_boundaryStabilizer_iff S le_rfl hinj hrange hx e he _).1 h
    refine surfaceRelator_not_commute (g := 0) ?_
    have h' := congrArg e hk
    simp only [map_zpow, he, e.apply_symm_apply] at h'
    exact h' ▸ (Commute.refl _).zpow_right k

/-- The twists of the handles are in the stabiliser: for every integers `nᵢ` the automorphism
`xᵢ ↦ xᵢ`, `yᵢ ↦ yᵢ xᵢ ^ nᵢ`, and the one with the letters exchanged. -/
theorem exists_twist_mem_boundaryStabilizer :
    ∃ b : FreeGroupBasis (Fin g ⊕ Fin g) (FundamentalGroup S.carrier S.basepoint),
      ∀ n : Fin g → ℤ,
        (∃ a ∈ S.boundaryStabilizer, ∀ i, a (b (.inl i)) = b (.inl i) ∧
          a (b (.inr i)) = b (.inr i) * b (.inl i) ^ n i) ∧
        ∃ a ∈ S.boundaryStabilizer, ∀ i, a (b (.inr i)) = b (.inr i) ∧
          a (b (.inl i)) = b (.inl i) * b (.inr i) ^ n i := by
  obtain ⟨γ, hx, e, hinj, hrange, he⟩ := S.exists_boundaryBasis
  refine ⟨FreeGroupBasis.ofRepr e, fun n => ?_⟩
  have hb : ∀ j, FreeGroupBasis.ofRepr e j = e.symm (FreeGroup.of j) := fun _ => rfl
  have hm : ∀ a : MulAut (FreeGroup (Fin g ⊕ Fin g)), a (surfaceRelator g) = surfaceRelator g →
      (e.trans a).trans e.symm ∈ S.boundaryStabilizer := fun a ha => by
    refine (mem_boundaryStabilizer_iff S hinj hrange hx _).2 (e.injective ?_)
    simp only [MulEquiv.trans_apply, e.apply_symm_apply]
    rw [he, ha]
  refine ⟨⟨_, hm _ (FurtherTheory.BoundaryStabilizer.twist_surfaceRelator n).1, fun i => ?_⟩,
    ⟨_, hm _ (FurtherTheory.BoundaryStabilizer.twist_surfaceRelator n).2, fun i => ?_⟩⟩ <;>
  simp [hb, FurtherTheory.BoundaryStabilizer.upperTwist, FurtherTheory.BoundaryStabilizer.upperHom,
    FurtherTheory.BoundaryStabilizer.lowerTwist, FurtherTheory.BoundaryStabilizer.lowerHom]

/-- The value `A₀(F/F₂) = Sp(g, ℤ)`: the matrices on `H` of the members are exactly the
symplectic ones. -/
theorem exists_matrix_range_eq_symplecticGroup :
    ∃ b : FreeGroupBasis (Fin g ⊕ Fin g) (FundamentalGroup S.carrier S.basepoint),
      ∀ A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
        (∃ a ∈ S.boundaryStabilizer, Matrix.of (fun p q => (b.lift (fun r => Multiplicative.ofAdd
            (if r = p then (1 : ℤ) else 0)) (a (b q))).toAdd) = A) ↔
          A ∈ Matrix.symplecticGroup (Fin g) ℤ := by
  obtain ⟨γ, hx, e, hinj, hrange, he⟩ := S.exists_boundaryBasis
  refine ⟨FreeGroupBasis.ofRepr e, fun A => Iff.trans ?_
    (FurtherTheory.BoundaryStabilizer.exists_exponentMatrix_eq_iff A)⟩
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨(e.symm.trans a).trans e, ?_, rfl⟩
    show e (a (e.symm _)) = _
    rw [← he, e.symm_apply_apply, (mem_boundaryStabilizer_iff S hinj hrange hx a).1 ha]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨(e.trans a).trans e.symm,
      (mem_boundaryStabilizer_iff S hinj hrange hx _).2 (e.injective (by
        simp only [MulEquiv.trans_apply, e.apply_symm_apply]
        rw [he, ha])), ?_⟩
    ext p q
    exact congrArg (fun w => Multiplicative.toAdd (FreeGroup.lift (fun r =>
      Multiplicative.ofAdd (if r = p then (1 : ℤ) else 0)) w))
      ((e.apply_symm_apply _).trans (congrArg a (e.apply_symm_apply _)))

/-! ### The Johnson filtration -/

/-- The `k`-th term consists of the classes with `φ_*(x) ≡ x` modulo `Γ_{k+1} π`. -/
theorem inJohnsonTerm_iff (k : ℕ) (φ : S.homeoGroup) :
    S.InJohnsonTerm k φ ↔ ∀ x, x⁻¹ * (S.piMap (QuotientGroup.mk φ)).1 x ∈
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries k := by
  constructor
  · intro h x
    have hx : (QuotientGroup.mk ((S.piMap
        (QuotientGroup.mk φ)).1 x) : FundamentalGroup S.carrier S.basepoint ⧸ _) =
        QuotientGroup.mk x := DFunLike.congr_fun h (QuotientGroup.mk x)
    exact QuotientGroup.eq.1 hx.symm
  · exact fun h => QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x =>
      (QuotientGroup.eq.2 (h x)).symm)

/-- The term of index `0` is everything. -/
theorem inJohnsonTerm_zero (φ : S.homeoGroup) : S.InJohnsonTerm 0 φ :=
  (inJohnsonTerm_iff S 0 φ).2 fun _ => Subgroup.mem_top _

/-- The identity lies in every term, and the terms decrease. -/
theorem inJohnsonTerm_one_and_antitone :
    (∀ k, S.InJohnsonTerm k 1) ∧
      ∀ (φ : S.homeoGroup) (j k : ℕ), j ≤ k → S.InJohnsonTerm k φ → S.InJohnsonTerm j φ := by
  refine ⟨fun k => (inJohnsonTerm_iff S k 1).2 fun x => ?_, fun φ j k hjk h =>
    (inJohnsonTerm_iff S j φ).2 fun x =>
      Subgroup.lowerCentralSeries_antitone _ hjk ((inJohnsonTerm_iff S k φ).1 h x)⟩
  rw [show (S.piMap (QuotientGroup.mk 1)).1 x = x from DFunLike.congr_fun S.loopMap_one x,
    inv_mul_cancel]
  exact one_mem _

/-- The term of index `1` is the kernel of the action on `H`. -/
theorem inJohnsonTerm_one_iff (φ : S.homeoGroup) :
    S.InJohnsonTerm 1 φ ↔ ∀ x, S.homologyClass ((S.piMap
        (QuotientGroup.mk φ)).1 x) = S.homologyClass x := by
  have := IsOfType.pathConnectedSpace S.isOfType
  rw [inJohnsonTerm_iff]
  refine forall_congr' fun x => ?_
  refine Iff.trans ?_ (Hurewicz.loopClass_eq_iff (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)) S.basepoint _ _).symm
  rw [eq_comm]
  refine Iff.trans ?_ QuotientGroup.eq.symm
  rw [Subgroup.top_lowerCentralSeries_one]

/-- A map carrying a path to another commutes with the transports along them. -/
theorem mapOfEq_fundamentalGroupMulEquivOfPath {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) {x y : X} (p : Path x y) {x' y' : Y} (hx : f x = x')
    (hy : f y = y') (p' : Path x' y') (hp : ∀ t, f (p t) = p' t) (u : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq f hy (FundamentalGroup.fundamentalGroupMulEquivOfPath p u) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath p' (FundamentalGroup.mapOfEq f hx u) := by
  subst hx hy
  rw [FundamentalGroup.mapOfEq_rfl, FundamentalGroup.mapOfEq_rfl,
    FundamentalGroup.map_fundamentalGroupMulEquivOfPath,
    show p.map f.continuous = p' from Path.ext (funext hp)]

/-- The choice of the base point on the circle is harmless: transport along an arc of the circle
commutes with the action of the homeomorphisms fixing it, so the filtration is the same. -/
theorem inJohnsonTerm_basepoint {q : S.carrier} (hq : q ∈ manifoldBoundary 2 S.carrier) :
    ∃ e : FundamentalGroup S.carrier S.basepoint ≃* FundamentalGroup S.carrier q,
      ∀ φ : S.homeoGroup, ∀ φ' : ({ S with basepoint := q, basepoint_mem := hq } :
        OneBoundary g).homeoGroup, (φ' : S.carrier ≃ₜ S.carrier) = φ →
      (∀ x, ((({ S with basepoint := q, basepoint_mem := hq } :
          OneBoundary g)).piMap (QuotientGroup.mk φ')).1 (e x) =
        e ((S.piMap (QuotientGroup.mk φ)).1 x)) ∧
      ∀ k, ({ S with basepoint := q, basepoint_mem := hq } : OneBoundary g).InJohnsonTerm k φ' ↔
        S.InJohnsonTerm k φ := by
  obtain ⟨γ, hx, -, -, hrange, -⟩ := S.exists_boundaryBasis
  obtain ⟨z, rfl⟩ : q ∈ range γ := hrange ▸ hq
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  let p : Path S.basepoint (γ z) := ((PathConnectedSpace.somePath 1 z).map γ.continuous).cast
    hx.symm rfl
  have hp : ∀ t, p t ∈ manifoldBoundary 2 S.carrier := fun t => by
    change p t ∈ S.boundary
    rw [← hrange]
    exact Set.mem_range_self _
  let S' : OneBoundary g := { S with basepoint := γ z, basepoint_mem := hq }
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  refine ⟨e, fun φ φ' hφ => ?_⟩
  have he : ∀ x, (S'.piMap (QuotientGroup.mk φ')).1 (e x) =
      e ((S.piMap (QuotientGroup.mk φ)).1 x) := by
    obtain ⟨f', hf'⟩ := φ'
    obtain rfl : f' = (φ : S.carrier ≃ₜ S.carrier) := hφ
    exact fun x => mapOfEq_fundamentalGroupMulEquivOfPath
      ((φ : S.carrier ≃ₜ S.carrier) : C(S.carrier, S.carrier)) p
      (φ.2.1 _ S.basepoint_mem) (φ.2.1 _ hq) p (fun t => φ.2.1 _ (hp t)) x
  have hlow : ∀ k, ((⊤ : Subgroup (FundamentalGroup S.carrier
      S.basepoint)).lowerCentralSeries k).map e.toMonoidHom =
      (⊤ : Subgroup (FundamentalGroup S.carrier (γ z))).lowerCentralSeries k := fun k => by
    rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective _ e.surjective]
  refine ⟨he, fun k => (inJohnsonTerm_iff S' k φ').trans (Iff.trans ?_
    (inJohnsonTerm_iff S k φ).symm)⟩
  refine e.toEquiv.forall_congr_right.symm.trans (forall_congr' fun x => ?_)
  change (e x)⁻¹ * (S'.piMap (QuotientGroup.mk φ')).1 (e x) ∈ _ ↔ _
  rw [he, ← map_inv, ← map_mul, ← hlow k]
  exact Subgroup.mem_map_iff_mem e.injective

/-! ### The Johnson homomorphism of an automorphism -/

/-- The automorphism of a nilpotent quotient induced by an automorphism of `π`. -/
def quotientAut (a : MulAut (FundamentalGroup S.carrier S.basepoint)) (k : ℕ) :
    MulAut (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries k) :=
  MonoidHom.toMulEquiv (QuotientGroup.map _ _ a.toMonoidHom (Group.lowerCentralSeries_le_comap _ k))
    (QuotientGroup.map _ _ a.symm.toMonoidHom (Group.lowerCentralSeries_le_comap _ k))
    (QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x =>
      congrArg QuotientGroup.mk (a.symm_apply_apply x)))
    (QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x =>
      congrArg QuotientGroup.mk (a.apply_symm_apply x)))

/-- Its value at the class of an element is the class of the image. -/
theorem quotientAut_mk (a : MulAut (FundamentalGroup S.carrier S.basepoint)) (k : ℕ)
    (x : FundamentalGroup S.carrier S.basepoint) :
    quotientAut S a k (QuotientGroup.mk x) = QuotientGroup.mk (a x) :=
  rfl

/-- The homomorphism of an induced automorphism is that of the pair `(id, a)`. -/
theorem isJohnsonHom_quotientAut (a : MulAut (FundamentalGroup S.carrier S.basepoint)) (k : ℕ)
    (τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)) :
    S.IsJohnsonHom k (quotientAut S a (k + 1)) τ ↔
      S.IsJohnsonPair (MonoidHom.id _) a.toMonoidHom k τ :=
  isJohnsonHom_iff_pair (fun x => by rw [S.map_lowerCentralQuotient_id]; rfl)
    (S.bijective_map_lowerCentralQuotient_id (k + 1)).1

/-- The value at the class of `x` is the class of `σ(x) x⁻¹`, in this order. -/
theorem isJohnsonHom_iff (k : ℕ)
    (σ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 1)))
    (τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)) :
    S.IsJohnsonHom k σ τ ↔ ∀ x w, σ (QuotientGroup.mk x) = QuotientGroup.mk w →
      ((τ (S.homologyClass x)).toMul : FundamentalGroup S.carrier S.basepoint ⧸
        (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 1)) =
        QuotientGroup.mk (w * x⁻¹) := by
  refine ⟨fun h x w hw => ?_, fun h x => ?_⟩
  · rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← hw, h x, mul_inv_cancel_right]
  · obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (σ (QuotientGroup.mk x))
    rw [h x w hw.symm, QuotientGroup.mk_mul, QuotientGroup.mk_inv, inv_mul_cancel_right, hw]

/-- The identity has the zero homomorphism and no other. -/
theorem isJohnsonHom_one_iff (k : ℕ) (τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)) :
    S.IsJohnsonHom k 1 τ ↔ τ = 0 := by
  have h0 : S.IsJohnsonHom k 1 0 := fun x => by
    rw [MulAut.one_apply, AddMonoidHom.zero_apply, toMul_zero, OneMemClass.coe_one, one_mul]
  exact ⟨fun h => h.eq h0, fun h => h ▸ h0⟩

/-- An automorphism has a Johnson homomorphism in degree `k`, and then exactly one, if and only if
it is the identity modulo `Γ_{k+1}`. -/
theorem existsUnique_isJohnsonHom_iff (k : ℕ)
    (σ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 1))) :
    (∃! τ, S.IsJohnsonHom k σ τ) ↔ ∀ x w, σ (QuotientGroup.mk x) = QuotientGroup.mk w →
      w * x⁻¹ ∈ (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries k := by
  refine ⟨fun ⟨τ, hτ, _⟩ x w hw => ?_, fun h => ?_⟩
  · exact (Group.mk_mem_lowerCentralPiece_iff k _).1
      ((isJohnsonHom_iff S k σ τ).1 hτ x w hw ▸ (τ (S.homologyClass x)).toMul.2)
  · let b := S.nonempty_freeGroupBasis.some
    choose v hv using fun i => QuotientGroup.mk_surjective (σ (QuotientGroup.mk (b i)))
    have hf : σ.toMonoidHom.comp (QuotientGroup.mk' _) = (QuotientGroup.mk' _).comp (b.lift v) :=
      b.ext_hom _ _ fun i => (hv i).symm.trans (congrArg _ (by simp))
    have hfx : ∀ x, σ (QuotientGroup.mk x) = QuotientGroup.mk (b.lift v x) :=
      DFunLike.congr_fun hf
    obtain ⟨τ, hτ⟩ := S.exists_isJohnsonPair (f' := b.lift v)
      (S.bijective_map_lowerCentralQuotient_id k).1
      (S.bijective_map_lowerCentralQuotient_id (k + 1))
      (QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => by
        have h0 := (QuotientGroup.eq_one_iff _).2 (h x (b.lift v x) (hfx x))
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one] at h0
        exact h0.symm))
    have hτ' : S.IsJohnsonHom k σ τ := (isJohnsonHom_iff_pair (fun q => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      rw [S.map_lowerCentralQuotient_id, hfx]
      rfl) (S.bijective_map_lowerCentralQuotient_id (k + 1)).1).2 hτ
    exact ⟨τ, hτ', fun τ' h' => h'.eq hτ'⟩

/-- For `k = 0` the inversion of the abelianisation has exactly one homomorphism, and it takes the
class of `x` to that of `x⁻¹ x⁻¹`. -/
theorem existsUnique_isJohnsonHom_inv_zero :
    (∃ σ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
        (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (0 + 1)),
      (∀ q, σ q = q⁻¹) ∧ ∃! τ, S.IsJohnsonHom 0 σ τ) ∧
    ∀ σ τ, (∀ q, σ q = q⁻¹) → S.IsJohnsonHom 0 σ τ → ∀ x,
      ((τ (S.homologyClass x)).toMul : FundamentalGroup S.carrier S.basepoint ⧸
        (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (0 + 1)) =
        QuotientGroup.mk (x⁻¹ * x⁻¹) := by
  have hc : ∀ p q : FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (0 + 1),
      p * q = q * p := fun p q => by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective p
    exact (Subgroup.mem_center_iff.1 (Group.lowerCentralPiece_le_center 0
      ((Group.mk_mem_lowerCentralPiece_iff 0 w).2 (Subgroup.mem_top _))) q).symm
  refine ⟨⟨⟨⟨fun q => q⁻¹, fun q => q⁻¹, inv_inv, inv_inv⟩,
      fun p q => (mul_inv_rev p q).trans (hc _ _)⟩, fun _ => rfl,
    (existsUnique_isJohnsonHom_iff S 0 _).2 fun _ _ _ => Subgroup.mem_top _⟩, ?_⟩
  exact fun σ τ hσ h x => (isJohnsonHom_iff S 0 σ τ).1 h x x⁻¹ (hσ _)

/-- For `k ≥ 1` an automorphism with a Johnson homomorphism fixes the piece of degree `k + 1`. -/
theorem isJohnsonHom_fixes {k : ℕ} (hk : 1 ≤ k)
    {σ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 1))}
    {τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)}
    (h : S.IsJohnsonHom k σ τ)
    (u : Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k) : σ u = u := by
  have := Surface.IsOfType.pathConnectedSpace S.isOfType
  obtain ⟨w, hw, hwu⟩ := u.2
  have hab : Abelianization.of w = Abelianization.of 1 := by
    rw [map_one]
    refine (QuotientGroup.eq_one_iff w).2 ?_
    rw [← Subgroup.top_lowerCentralSeries_one]
    exact Subgroup.lowerCentralSeries_antitone _ hk hw
  have h0 : S.homologyClass w = 0 :=
    ((Hurewicz.loopClass_eq_iff (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      (ULift.moduleEquiv (R := ℤ) (M := ℤ)) S.basepoint w 1).2 hab).trans (map_zero _)
  rw [← hwu, QuotientGroup.mk'_apply, h w, h0, map_zero, toMul_zero, OneMemClass.coe_one, one_mul]

/-- For `k ≥ 1` the inverse automorphism has the opposite homomorphism, `x ↦ x σ(x)⁻¹`: the sign
printed on page 25 of Garoufalidis and Levine. -/
theorem isJohnsonHom_inv {k : ℕ} (hk : 1 ≤ k)
    {σ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 1))}
    {τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)}
    (h : S.IsJohnsonHom k σ τ) :
    ∃ τ', S.IsJohnsonHom k σ⁻¹ τ' ∧ (∀ c, τ' c = -τ c) ∧ ∀ x,
      ((τ' (S.homologyClass x)).toMul : FundamentalGroup S.carrier S.basepoint ⧸
        (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 1)) =
        QuotientGroup.mk x * (σ (QuotientGroup.mk x))⁻¹ := by
  have hn : ∀ c, τ.comp (-AddMonoidHom.id _) c = -τ c := fun c => map_neg τ c
  refine ⟨τ.comp (-AddMonoidHom.id _), fun x => σ.injective ?_, hn, fun x => ?_⟩
  · have hu := isJohnsonHom_fixes S hk h (τ (S.homologyClass x)).toMul
    rw [MulAut.apply_inv_self, hn, toMul_neg, Subgroup.coe_inv, map_mul, map_inv, hu, h x,
      inv_mul_cancel_left]
  · rw [hn, toMul_neg, Subgroup.coe_inv, h x, mul_inv_rev, mul_inv_cancel_left]

/-- For `k ≥ 1` the homomorphism of a product is the sum. -/
theorem isJohnsonHom_mul {k : ℕ} (hk : 1 ≤ k)
    {σ₁ σ₂ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 1))}
    {τ₁ τ₂ τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)}
    (h₁ : S.IsJohnsonHom k σ₁ τ₁) (h₂ : S.IsJohnsonHom k σ₂ τ₂)
    (hτ : ∀ c, τ c = τ₁ c + τ₂ c) : S.IsJohnsonHom k (σ₁ * σ₂) τ := by
  intro x
  rw [MulAut.mul_apply, h₂ x, map_mul, isJohnsonHom_fixes S hk h₁, h₁ x, hτ,
    toMul_add, Subgroup.coe_mul, ← mul_assoc]
  exact congrArg (· * _) (Subgroup.mem_center_iff.1
    (Group.lowerCentralPiece_le_center k (τ₁ (S.homologyClass x)).toMul.2) _)

/-- The `k`-th term of the filtration is where `φ_*` has a homomorphism of degree `k`. -/
theorem inJohnsonTerm_iff_existsUnique_isJohnsonHom (k : ℕ) (φ : S.homeoGroup) :
    S.InJohnsonTerm k φ ↔
      ∃! τ, S.IsJohnsonHom k (quotientAut S (S.piMap (QuotientGroup.mk φ)).1 (k + 1)) τ := by
  rw [inJohnsonTerm_iff, existsUnique_isJohnsonHom_iff]
  refine ⟨fun h x w hw => ?_, fun h x => Subgroup.Normal.mem_comm inferInstance (h x _ rfl)⟩
  rw [quotientAut_mk, QuotientGroup.eq] at hw
  have h1 := Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ k) hw
  have h2 := mul_mem (h x) h1
  rw [mul_assoc, mul_inv_cancel_left] at h2
  exact Subgroup.Normal.mem_comm inferInstance h2

/-! ### A Dehn twist of the holed torus -/

/-- A Dehn twist of the holed torus adds one to the value of a homomorphism to `ℤ` at a loop. -/
theorem exists_twist_holedTorus : ∃ (S : OneBoundary 1) (φ : S.homeoGroup)
    (x : FundamentalGroup S.carrier S.basepoint)
    (h : FundamentalGroup S.carrier S.basepoint →* Multiplicative ℤ),
    h ((S.piMap (QuotientGroup.mk φ)).1 x) = h x * Multiplicative.ofAdd 1 := by
  obtain ⟨z, μ, hμ⟩ := HomologyCylinder.HoledTorus.exists_rOrientation
  obtain ⟨x, h, hxh⟩ := HomologyCylinder.HoledTorus.exists_twist_loop
  let S : OneBoundary 1 :=
    { carrier := ↥HomologyCylinder.HoledTorus.holed
      isOfType := HomologyCylinder.HoledTorus.isOfType_holed
      fundamentalClass := z
      exists_orientation := ⟨μ, hμ⟩
      basepoint := HomologyCylinder.HoledTorus.base
      basepoint_mem := HomologyCylinder.HoledTorus.base_mem }
  exact ⟨S, ⟨HomologyCylinder.HoledTorus.twist, (mem_homeoGroup_iff S _).2
    fun y hy => HomologyCylinder.HoledTorus.twist_mem_fixing y hy⟩, x, h, hxh⟩

/-- The twist acts nontrivially on `H`: it is outside the first term, has a nontrivial mapping
class. -/
theorem exists_twist_nontrivial : ∃ (S : OneBoundary 1) (φ : S.homeoGroup),
    ¬S.InJohnsonTerm 1 φ ∧ (QuotientGroup.mk φ : S.MappingClassGroup) ≠ 1 := by
  obtain ⟨S, φ, x, h, hxh⟩ := exists_twist_holedTorus
  have hn : ¬S.InJohnsonTerm 1 φ := by
    intro h1
    have hk : x⁻¹ * (S.piMap (QuotientGroup.mk φ)).1 x ∈ h.ker := by
      have hm := (inJohnsonTerm_iff S 1 φ).1 h1 x
      rw [Subgroup.top_lowerCentralSeries_one] at hm
      exact Abelianization.commutator_subset_ker h hm
    rw [MonoidHom.mem_ker, map_mul, map_inv, hxh, inv_mul_cancel_left] at hk
    exact one_ne_zero (ofAdd_eq_one.1 hk)
  refine ⟨S, φ, hn, fun e => hn ?_⟩
  rw [inJohnsonTerm_iff, e, map_one]
  exact fun y => by rw [OneMemClass.coe_one, MulAut.one_apply, inv_mul_cancel]; exact one_mem _

/-- The Johnson homomorphism of degree `0` of the twist is not zero. -/
theorem exists_isJohnsonHom_twist : ∃ (S : OneBoundary 1) (φ : S.homeoGroup) (τ : _),
    S.IsJohnsonHom 0 (quotientAut S (S.piMap (QuotientGroup.mk φ)).1 (0 + 1)) τ ∧ τ ≠ 0 := by
  obtain ⟨S, φ, hn, -⟩ := exists_twist_nontrivial
  obtain ⟨τ, hτ, -⟩ := (inJohnsonTerm_iff_existsUnique_isJohnsonHom S 0 φ).1
    (inJohnsonTerm_zero S φ)
  have hp := (isJohnsonHom_quotientAut S _ 0 τ).1 hτ
  exact ⟨S, φ, τ, hτ, fun e => hn (((hp.eq_zero_iff
    (S.bijective_map_lowerCentralQuotient_id (0 + 1)).1).1 e).symm.trans
      (S.map_lowerCentralQuotient_id (0 + 1)))⟩

/-- A twist of the holed torus gives an automorphism in the stabiliser other than the identity. -/
theorem exists_piMap_ne_one : ∃ (S : OneBoundary 1) (φ : S.MappingClassGroup),
    S.piMap φ ≠ 1 := by
  obtain ⟨S, φ, x, h, hxh⟩ := exists_twist_holedTorus
  refine ⟨S, QuotientGroup.mk φ, fun e => ?_⟩
  rw [e, OneMemClass.coe_one, MulAut.one_apply] at hxh
  exact one_ne_zero (ofAdd_eq_one.1 (mul_eq_left.1 hxh.symm))

/-- The mapping class group of the holed torus is not trivial. -/
theorem exists_nontrivial_mappingClassGroup :
    ∃ S : OneBoundary 1, Nontrivial S.MappingClassGroup := by
  obtain ⟨S, φ, -, h⟩ := exists_twist_nontrivial
  exact ⟨S, _, _, h⟩

/-- The twist along the boundary of the holed torus acts by conjugation with a commutator: it is a
member of the terms of index `1` and `2`, not of index `3`, and does not act as the identity. -/
theorem exists_inJohnsonTerm_ne_one : ∃ (S : OneBoundary 1) (φ : S.homeoGroup),
    S.InJohnsonTerm 1 φ ∧ S.InJohnsonTerm 2 φ ∧ ¬S.InJohnsonTerm 3 φ ∧
      S.piMap (QuotientGroup.mk φ) ≠ 1 := by
  obtain ⟨S, φ, h1, h2, h3, -⟩ := Surface.OneBoundary.exists_inJohnsonTerm_two
  refine ⟨S, φ, h1, h2, h3, fun e => h3 ((inJohnsonTerm_iff S 3 φ).2 fun x => ?_)⟩
  rw [e, OneMemClass.coe_one, MulAut.one_apply, inv_mul_cancel]
  exact one_mem _

open HomologyCylinder.HoledTorus in
/-- Turning the collar is a free isotopy from the identity to the twist along the boundary. -/
theorem isotopicThrough_boundaryTwist : Homeomorph.IsotopicThrough ⊤ boundaryTwist 1 := by
  have hq : Continuous fun p : unitInterval × ↥holed => ((p.1 : ℝ), p.2) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  let F : C(unitInterval × ↥holed, ↥holed) :=
    ⟨(fun q : ℝ × ↥holed => collarTurn (2 * Real.pi * q.1) q.2) ∘
      fun p : unitInterval × ↥holed => ((p.1 : ℝ), p.2), continuous_collarTurn.comp hq⟩
  refine Homeomorph.IsotopicThrough.symm (Homeomorph.isotopicThrough_iff.2
    ⟨F, fun x => ?_, fun x => ?_, fun t => ⟨collarTurn (2 * Real.pi * (t : ℝ)),
      Subgroup.mem_top _, fun x => rfl⟩⟩)
  · exact Subtype.ext (by simp [F, collarTurn, turnTorus_zero])
  · exact Subtype.ext (by simp [F, collarTurn, boundaryTwist])

open HomologyCylinder.HoledTorus in
/-- The isotopies of the mapping class group fix the circle at every stage: the twist along the
boundary of the holed torus is undone by turning the collar, an isotopy which moves the circle,
and its class is not the trivial one, as it conjugates `π` by the boundary loop. -/
theorem exists_ne_one_of_isotopic_freely : ∃ (S : OneBoundary 1) (φ : S.homeoGroup),
    Homeomorph.IsotopicThrough ⊤ (φ : S.carrier ≃ₜ S.carrier) 1 ∧
      S.mappingClass φ ≠ S.mappingClass 1 := by
  obtain ⟨z, μ, hμ⟩ := exists_rOrientation
  have hγi : Function.Injective rimLoop := fun a b h => Surface.injective_circlePlane
    (isOpenEmbedding_chart.injective (congrArg Subtype.val h))
  have hb : ∀ w, ¬IsPlanarAt (rimLoop w) := fun w => by
    have h : rimLoop w ∈ TopManifold.boundary 2 ↥holed := rimLoop_mem w
    rwa [isOfType_holed.topManifold_boundary_eq_setOf_not_isPlanarAt] at h
  obtain ⟨e, he⟩ := isOfType_holed.exists_mulEquiv_circleClass rimLoop hγi hb
  let S : OneBoundary 1 :=
    { carrier := ↥holed
      isOfType := isOfType_holed
      fundamentalClass := z
      exists_orientation := ⟨μ, hμ⟩
      basepoint := rimLoop 1
      basepoint_mem := rimLoop_mem 1 }
  let φ : S.homeoGroup := ⟨boundaryTwist,
    (mem_homeoGroup_iff S _).2 fun y hy => boundaryTwist_mem_fixing y hy⟩
  refine ⟨S, φ, isotopicThrough_boundaryTwist, fun h => ?_⟩
  have h0 : boundaryTwist (rimLoop 1) = rimLoop 1 := boundaryTwist_mem_fixing _ (rimLoop_mem 1)
  have h1 : S.loopMap φ = MonoidHom.id _ :=
    S.loopMap_eq_id_of_isotopic
      ((QuotientGroup.eq_one_iff φ).1 (h.trans (QuotientGroup.mk_one _)))
  have h2 : FundamentalGroup.mapOfEq (boundaryTwist : C(↥holed, ↥holed)) h0
      (e.symm (FreeGroup.of (Sum.inl 0))) = e.symm (FreeGroup.of (Sum.inl 0)) :=
    DFunLike.congr_fun h1 _
  have hx := (mapOfEq_boundaryTwist h0 _).symm.trans h2
  have hd := congrArg (fun w => FreeGroup.lift (Sum.elim
    (fun _ : Fin 1 => Equiv.swap (0 : Fin 3) 1) fun _ : Fin 1 => Equiv.swap 1 2) (e w)) hx
  simp only [map_mul, map_inv, he, MulEquiv.apply_symm_apply] at hd
  simp [surfaceRelator] at hd
  exact absurd hd (by decide)

/-- A mapping class has a Johnson homomorphism of degree `2` which is not zero. -/
theorem exists_isJohnsonHom_two : ∃ (S : OneBoundary 1) (φ : S.homeoGroup), S.InJohnsonTerm 2 φ ∧
    ∃ τ, S.IsJohnsonHom 2 (quotientAut S (S.piMap (QuotientGroup.mk φ)).1 (2 + 1)) τ ∧
      τ ≠ 0 := by
  obtain ⟨S, φ, -, h2, -, τ, hτ, hne⟩ := Surface.OneBoundary.exists_inJohnsonTerm_two
  exact ⟨S, φ, h2, τ, (isJohnsonHom_quotientAut S _ 2 τ).2 hτ, hne⟩

/-! ### The intersection form -/

/-- A fundamental chain has the fundamental class, with its sign. -/
theorem relChainClass_isFundamentalChain {μ : singularChain S.carrier 2}
    (hμ : S.IsFundamentalChain μ) : relChainClass S.boundary 2 μ = S.fundamentalClass :=
  (IsFundamentalChain.spec S hμ).2

/-- The intersection number of `a` and `b` is the value on a cycle of `b` of a relative cocycle
dual to `a`. -/
theorem isIntersectionForm_apply
    {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    (hω : S.IsIntersectionForm ω) : ∃ μ : singularChain S.carrier 2, S.IsFundamentalChain μ ∧
      ∀ a b, ∃ (α : singularCochain S.carrier ℤ 1) (c : singularChain S.carrier 1),
        α ∈ relativeCocycles ℤ S.carrier ℤ S.boundary 1 ∧
        a = cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
          ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm (capChain 1 1 2 α μ)) ∧
        b = cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
          ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm c) ∧
        ω a b = Finsupp.linearCombination ℤ α c := by
  obtain ⟨μ, hμ, h⟩ := hω
  refine ⟨μ, hμ, fun a b => ?_⟩
  obtain ⟨α, β, hα, -, ha, hb, hab⟩ := h a b
  refine ⟨α, capChain 1 1 2 β μ, hα, ha, hb, ?_⟩
  rw [hab, linearCombination_capChain_eq_cochainCupAux, cochainCup_eq_cochainCupAux]

/-- The form does not depend on the fundamental chain or on the dual cocycles: for every such
chain and relative cocycles, the intersection number of the dual classes is the value of the cup
product. -/
theorem isIntersectionForm_apply_cup
    {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    (hω : S.IsIntersectionForm ω) {μ : singularChain S.carrier 2} (hμ : S.IsFundamentalChain μ)
    {α β : singularCochain S.carrier ℤ 1} (hα : α ∈ relativeCocycles ℤ S.carrier ℤ S.boundary 1)
    (hβ : β ∈ relativeCocycles ℤ S.carrier ℤ S.boundary 1) :
    ω (cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
        ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm (capChain 1 1 2 α μ)))
      (cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
        ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm (capChain 1 1 2 β μ))) =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 1 α β) μ :=
  hω.apply_cup hμ hα hβ

/-- The intersection form is unique and antisymmetric. -/
theorem isIntersectionForm_unique
    {ω ω' : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    (hω : S.IsIntersectionForm ω) (hω' : S.IsIntersectionForm ω') :
    ω' = ω ∧ ∀ a b, ω b a = -ω a b := by
  refine ⟨hω.eq hω', fun a b => ?_⟩
  obtain ⟨μ, hμ, h⟩ := id hω
  obtain ⟨hμS, -⟩ := IsFundamentalChain.spec S hμ
  obtain ⟨α, β, hα, hβ, rfl, rfl, e⟩ := h a b
  rw [hω.apply_cup hμ hβ hα, hω.apply_cup hμ hα hβ, linearCombination_cochainCup_swap hα hβ hμS]

/-- Every surface has a unimodular intersection form. -/
theorem exists_isIntersectionForm :
    ∃ ω, S.IsIntersectionForm ω ∧ Function.Bijective ω.flip :=
  S.exists_isIntersectionForm_bijective

/-- On a surface of genus `1` there are two loops with intersection numbers `±1` in the two
orders and `0` with themselves. -/
theorem exists_isIntersectionForm_holedTorus : ∃ (S : OneBoundary 1)
    (ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier)))
    (x y : FundamentalGroup S.carrier S.basepoint) (k : ℤ), k * k = 1 ∧ S.IsIntersectionForm ω ∧
      ω (S.homologyClass x) (S.homologyClass y) = k ∧
      ω (S.homologyClass y) (S.homologyClass x) = -k ∧
      ω (S.homologyClass x) (S.homologyClass x) = 0 := by
  obtain ⟨S, -, -⟩ := exists_holedTorus
  obtain ⟨γ, hx, e, hγ, hrange, he⟩ := S.exists_boundaryBasis
  obtain ⟨ω, k, hk, hω, hval, -⟩ := S.exists_isIntersectionForm_symplectic hγ hrange hx e he
  obtain ⟨h1, h2, h3, -⟩ := symplecticSum_single_apply (g := 1) 0 0
  refine ⟨S, ω, e.symm (FreeGroup.of (Sum.inl 0)), e.symm (FreeGroup.of (Sum.inr 0)), k, hk, hω,
    ?_, ?_, ?_⟩
  · rw [hval, h1, if_pos rfl, mul_one]
  · rw [hval, h2, if_pos rfl, mul_neg_one]
  · rw [hval, h3, mul_zero]

/-- On a surface of genus `1` some cup product of relative cocycles takes a value other than zero
on a fundamental chain, and it is the intersection number of the dual classes, in this order. -/
theorem exists_isIntersectionForm_cup_ne_zero : ∃ (S : OneBoundary 1)
    (ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier)))
    (μ : singularChain S.carrier 2) (α β : singularCochain S.carrier ℤ 1),
    S.IsIntersectionForm ω ∧ S.IsFundamentalChain μ ∧
      α ∈ relativeCocycles ℤ S.carrier ℤ S.boundary 1 ∧
      β ∈ relativeCocycles ℤ S.carrier ℤ S.boundary 1 ∧
      ω (cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
          ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm (capChain 1 1 2 α μ)))
        (cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
          ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm (capChain 1 1 2 β μ))) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 1 α β) μ ∧
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℤ ℤ) 1 1 α β) μ ≠ 0 := by
  obtain ⟨S, ω, x, y, k, hk, hω, hxy, -⟩ := exists_isIntersectionForm_holedTorus
  obtain ⟨μ, hμ, h⟩ := id hω
  obtain ⟨α, β, hα, hβ, hx, hy, e⟩ := h (S.homologyClass x) (S.homologyClass y)
  refine ⟨S, ω, μ, α, β, hω, hμ, hα, hβ, ?_, ?_⟩
  · rw [← hx, ← hy, e]
  · rw [← e, hxy]
    rintro rfl
    exact zero_ne_one ((zero_mul 0).symm.trans hk)

/-- **The sign of the form.**  If the loop of the boundary circle is the product of the
commutators `[aᵢ, bᵢ]` of a basis and the boundary of a fundamental chain is `k` times this loop,
then `aᵢ · bᵢ = k` and `bᵢ · aᵢ = -k`. -/
theorem isIntersectionForm_oriented_pair
    {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    (hω : S.IsIntersectionForm ω) {γ : C(Circle, S.carrier)} (hγ : Function.Injective γ)
    (hrange : range γ = S.boundary) (hx : γ 1 = S.basepoint)
    (e : FundamentalGroup S.carrier S.basepoint ≃* FreeGroup (Fin g ⊕ Fin g))
    (he : e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((FundamentalGroup.circleLoop γ).cast hx.symm hx.symm))) = surfaceRelator g)
    {μ : singularChain S.carrier 2} (hμ : S.IsFundamentalChain μ) {k : ℤ} (hk : k * k = 1)
    (hd : singularChainBoundary S.carrier 2 μ =
      k • Finsupp.single (Hurewicz.pathSimplex (FundamentalGroup.circleLoop γ)) 1) (i : Fin g) :
    ω (S.homologyClass (e.symm (FreeGroup.of (Sum.inl i))))
        (S.homologyClass (e.symm (FreeGroup.of (Sum.inr i)))) = k ∧
      ω (S.homologyClass (e.symm (FreeGroup.of (Sum.inr i))))
        (S.homologyClass (e.symm (FreeGroup.of (Sum.inl i)))) = -k := by
  classical
  have := S.isOfType.t2Space
  have := S.isOfType.pathConnectedSpace
  obtain ⟨A, hA⟩ := exists_dual_cocycles_of_boundary_eq γ hγ hx e he hk hd
  have key : ∀ x y, ω (S.homologyClass (e.symm (FreeGroup.of x)))
      (S.homologyClass (e.symm (FreeGroup.of y))) =
        k * symplecticSum (Pi.single x 1) (Pi.single y 1) := fun x y => by
    have hc : ∀ z, cycleClass ℤ (singularChainComplexB ℤ S.carrier) 1
        ((singularChainLinearEquivFinsupp ℤ S.carrier 1).symm
          (capChain 1 1 2 (A (Pi.single z 1)) μ)) =
        S.homologyClass (e.symm (FreeGroup.of z)) := fun z => by
      refine (hA _).2.1.trans ?_
      rw [Finset.sum_eq_single z (fun w _ hw => by rw [Pi.single_eq_of_ne hw, zero_smul])
        (fun h => absurd (Finset.mem_univ z) h), Pi.single_eq_same, one_smul]
      rfl
    rw [← hc x, ← hc y, isIntersectionForm_apply_cup S hω hμ (hrange ▸ (hA _).1)
      (hrange ▸ (hA _).1)]
    exact (hA _).2.2 _
  obtain ⟨h1, h2, -⟩ := symplecticSum_single_apply i i
  exact ⟨by rw [key, h1, if_pos rfl, mul_one], by rw [key, h2, if_pos rfl, mul_neg_one]⟩

/-- A chain bounded on the circle with the fundamental class gives a fundamental chain. -/
theorem isFundamentalChain_of_relChainClass_eq {z : singularChain S.carrier 2}
    (hz : singularChainBoundary S.carrier 2 z ∈ singularChainsIn S.carrier S.boundary 1)
    (hcl : relChainClass S.boundary 2 z = S.fundamentalClass) : S.IsFundamentalChain z := by
  refine ⟨((singularChainMap ℤ (toUniv S.carrier)).f 2).hom
    ((singularChainLinearEquivFinsupp ℤ S.carrier 2).symm z), isCycle_toRelativeChain hz, hcl, ?_⟩
  rw [singularChainMap_symm_apply, LinearEquiv.apply_symm_apply]
  show singularChainPush 2 ((ContinuousMap.id S.carrier).restrict univ)
    (singularChainPush 2 (toUniv S.carrier) z) = z
  rw [← singularChainPush_comp]
  exact Finsupp.mapDomain_id

/-- On the holed torus the boundary of a fundamental chain is `k = ±1` times the loop of the
commutator of two generators, and their intersection number in this order is `k`. -/
theorem exists_isIntersectionForm_oriented : ∃ (S : OneBoundary 1)
    (ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier)))
    (γ : C(Circle, S.carrier)) (hx : γ 1 = S.basepoint)
    (e : FundamentalGroup S.carrier S.basepoint ≃* FreeGroup (Fin 1 ⊕ Fin 1))
    (μ : singularChain S.carrier 2) (k : ℤ),
    S.IsIntersectionForm ω ∧ Function.Injective γ ∧ range γ = S.boundary ∧
      e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((FundamentalGroup.circleLoop γ).cast hx.symm hx.symm))) = surfaceRelator 1 ∧
      S.IsFundamentalChain μ ∧ k * k = 1 ∧
      singularChainBoundary S.carrier 2 μ =
        k • Finsupp.single (Hurewicz.pathSimplex (FundamentalGroup.circleLoop γ)) 1 ∧
      ω (S.homologyClass (e.symm (FreeGroup.of (Sum.inl 0))))
        (S.homologyClass (e.symm (FreeGroup.of (Sum.inr 0)))) = k := by
  obtain ⟨S, -, -⟩ := exists_holedTorus
  have := S.isOfType.t2Space
  obtain ⟨γ, hx, e, hγ, hrange, he⟩ := S.exists_boundaryBasis
  obtain ⟨ω, k, hk, hω, -, -, w, hw, hF⟩ :=
    S.exists_isIntersectionForm_symplectic hγ hrange hx e he
  have hwS : singularChainBoundary S.carrier 2 w ∈ singularChainsIn S.carrier S.boundary 1 := by
    have h := zsmul_single_circleLoop_mem γ 1
    rw [one_smul, hrange, ← hw] at h
    exact h
  obtain ⟨μ, hd, hμ⟩ : ∃ μ, singularChainBoundary S.carrier 2 μ =
      k • Finsupp.single (Hurewicz.pathSimplex (FundamentalGroup.circleLoop γ)) 1 ∧
      S.IsFundamentalChain μ := by
    refine ⟨k • w, by rw [map_zsmul, hw], isFundamentalChain_of_relChainClass_eq S ?_
      (((@relChainClass_zsmul _ _ S.boundary 2 w hwS k)).trans hF.symm)⟩
    rw [map_zsmul]
    exact Submodule.smul_mem _ k hwS
  exact ⟨S, ω, γ, hx, e, μ, k, hω, hγ, hrange, he, hμ, hk, hd,
    (isIntersectionForm_oriented_pair S hω hγ hrange hx e he hμ hk hd 0).1⟩

/-- In genus `0` the zero form is the only intersection form. -/
theorem isIntersectionForm_disc (S : OneBoundary 0)
    (ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))) :
    S.IsIntersectionForm ω ↔ ω = 0 := by
  obtain ⟨-, -, e, -⟩ := S.exists_boundaryBasis
  have h0 : ∀ a, a = (0 : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)) := fun a => by
    obtain ⟨v, rfl⟩ := (basisClass_bijective (FreeGroupBasis.ofRepr e)).2 a
    rw [Subsingleton.elim v 0, map_zero]
  have hz : ∀ ω' : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier)),
      ω' = 0 := fun ω' => LinearMap.ext fun a => by rw [h0 a, map_zero, map_zero]
  refine ⟨fun _ => hz ω, fun _ => ?_⟩
  obtain ⟨ω', h', -⟩ := S.exists_isIntersectionForm_bijective
  exact ((hz ω').trans (hz ω).symm) ▸ h'

open scoped Manifold in
/-- For a smooth structure whose fundamental cycles have the fundamental class of the surface, the
intersection form on middle homology of `Manifold.IsHomologyIntersectionForm` is this form. -/
theorem isIntersectionForm_of_isHomologyIntersectionForm
    [ChartedSpace (EuclideanHalfSpace 2) S.carrier] [IsManifold (𝓡∂ 2) 1 S.carrier]
    {o : Manifold.Orientation (𝓡∂ 2) S.carrier}
    (hc : ∀ μ : singularChain S.carrier (1 + 1), Manifold.IsFundamentalCycle o μ →
      S.IsFundamentalChain μ)
    {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    (hω : Manifold.IsHomologyIntersectionForm o (k := 1) ω) : S.IsIntersectionForm ω := by
  obtain ⟨⟨μ, hμ, hsurj⟩, hQ⟩ := hω
  have hb : (𝓡∂ 2).boundary S.carrier = S.boundary :=
    TopManifold.boundary_eq_modelBoundary.symm
  refine ⟨μ, hc μ hμ, fun a b => ?_⟩
  obtain ⟨α, hα⟩ := hsurj a
  obtain ⟨β, hβ⟩ := hsurj b
  exact ⟨α.1, β.1, hb ▸ α.2, hb ▸ β.2, hα.eq_cycleClass, hβ.eq_cycleClass,
    hQ μ α β a b hμ hα hβ⟩

/-! ### The tensor of an automorphism -/

variable {X : Type} (b : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint))

/-- For the tensor `x ⊗ u` the value at `h` is `ω([b x], h) u`, up to the sign of the order of
composition. -/
theorem isJohnsonTensor_single {k : ℕ}
    {σ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 1))}
    {τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)}
    {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    {Φ : Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k) ≃+
      FreeLieAlgebra.gradedPart ℤ X (k + 1)}
    (hτ : S.IsJohnsonHom k σ τ) (hI : S.IsIntersectionForm ω) (hL : b.IsLieClassEquiv k Φ)
    (x : X) (u : FreeLieAlgebra ℤ X)
    (ht : S.IsJohnsonTensor b k σ (Finsupp.single x 1 ⊗ₜ[ℤ] u))
    (h : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)) :
    ω (S.homologyClass (b x)) h • u = (-1 : ℤ) ^ k • (Φ (τ h) : FreeLieAlgebra ℤ X) := by
  obtain ⟨τ', ω', Φ', hτ', hI', hL', -, hc⟩ := ht
  rw [hτ'.eq hτ, hI.eq hI', hL'.eq hL] at hc
  rw [← hc h, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, LinearMap.comp_apply,
    basisClass_single, LinearMap.BilinForm.flip_apply]

/-- The contraction of a tensor from a homogeneous part stays in that part. -/
theorem contract_mem_gradedPart {R Y : Type*} [CommRing R] {n : ℕ} (χ : (Y →₀ R) →ₗ[R] R)
    (t : (Y →₀ R) ⊗[R] FreeLieAlgebra R Y)
    (ht : t ∈ LinearMap.range
      (LinearMap.lTensor (Y →₀ R) (FreeLieAlgebra.gradedPart R Y n).subtype)) :
    FreeLieAlgebra.contract χ t ∈ FreeLieAlgebra.gradedPart R Y n := by
  obtain ⟨w, rfl⟩ := ht
  induction w using TensorProduct.induction_on with
  | zero => simp [FreeLieAlgebra.contract]
  | tmul v z =>
    rw [LinearMap.lTensor_tmul, FreeLieAlgebra.contract_tmul]
    exact Submodule.smul_mem _ _ z.2
  | add v z hv hz =>
    simp only [FreeLieAlgebra.contract, map_add] at hv hz ⊢
    exact add_mem hv hz

/-- In degree `0` a bracket of two generators gives no tensor. -/
theorem not_isJohnsonTensor_bracket
    (σ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (0 + 1)))
    {i j : X} (hij : i ≠ j) :
    ¬S.IsJohnsonTensor b 0 σ
      (Finsupp.single i 1 ⊗ₜ[ℤ] ⁅FreeLieAlgebra.of ℤ i, FreeLieAlgebra.of ℤ j⁆) := by
  rintro ⟨-, -, -, -, -, -, ht, -⟩
  have hc := contract_mem_gradedPart (Finsupp.lapply i) _ ht
  have hc' : ⁅FreeLieAlgebra.of ℤ i, FreeLieAlgebra.of ℤ j⁆ ∈
      FreeLieAlgebra.gradedPart ℤ X (0 + 1) := by
    refine Eq.subst (motive := (· ∈ _)) ?_ hc
    refine (FreeLieAlgebra.contract_tmul _ _ _).trans ?_
    rw [Finsupp.lapply_apply, Finsupp.single_eq_same]
    exact one_zsmul _
  have h2 : ⁅FreeLieAlgebra.of ℤ i, FreeLieAlgebra.of ℤ j⁆ ∈
      FreeLieAlgebra.gradedPart ℤ X (1 + 1) :=
    FreeLieAlgebra.lie_mem_gradedPart (FreeLieAlgebra.of_mem_gradedPart_one i)
      (FreeLieAlgebra.of_mem_gradedPart_one j)
  have h0 := FreeAlgebra.eq_zero_of_mem_gradedPart_of_mem_gradedPart (show 0 + 1 ≠ 1 + 1 by norm_num)
    (FreeLieAlgebra.toFreeAlgebra_mem_gradedPart hc')
    (FreeLieAlgebra.toFreeAlgebra_mem_gradedPart h2)
  rw [FreeLieAlgebra.toFreeAlgebra_lie, FreeLieAlgebra.toFreeAlgebra_of,
    FreeLieAlgebra.toFreeAlgebra_of, sub_eq_zero] at h0
  exact FreeAlgebra.ι_mul_ι_ne_ι_mul_ι hij h0

/-- A generator of a free Lie ring is not a torsion element. -/
theorem eq_zero_of_smul_of_eq_zero {Y : Type*} {y : Y} {k : ℤ}
    (h : k • FreeLieAlgebra.of ℤ y = 0) : k = 0 :=
  Finsupp.single_eq_zero.1 (linearIndependent_iff.1
    (FreeLieAlgebra.linearIndependent_of (R := ℤ)) (Finsupp.single y k)
    (by rwa [Finsupp.linearCombination_single]))

/-- An automorphism has a tensor in a finite basis exactly when it has a Johnson homomorphism, and
then only one. -/
theorem existsUnique_isJohnsonTensor_iff [Fintype X] (k : ℕ)
    (σ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 1))) :
    (∃! t, S.IsJohnsonTensor b k σ t) ↔ ∃ τ, S.IsJohnsonHom k σ τ := by
  refine ⟨fun ⟨t, ⟨τ, _, _, hτ, _⟩, _⟩ => ⟨τ, hτ⟩, fun ⟨τ, hτ⟩ => ?_⟩
  obtain ⟨ω, hI, hω⟩ := S.exists_isIntersectionForm_bijective
  obtain ⟨Φ, hL, -⟩ := b.exists_isLieClassEquiv k
  obtain ⟨t, ht⟩ := exists_isJohnsonPairTensor b hI hL hω (τ := τ)
  have hs : ∀ u : (X →₀ ℤ) ⊗[ℤ] FreeLieAlgebra ℤ X, (-1 : ℤ) ^ k • (-1 : ℤ) ^ k • u = u :=
    fun u => by rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  refine ⟨(-1 : ℤ) ^ k • t, (isJohnsonTensor_iff_pairTensor hτ hI hL _).2 ((hs t).symm ▸ ht),
    fun t' ht' => ?_⟩
  rw [← hs t', IsJohnsonPairTensor.eq b hω.2 ht
    ((isJohnsonTensor_iff_pairTensor hτ hI hL t').1 ht')]

/-- The value at `h` of the tensor `x ⊗ x` is read with the tensor factor in the first slot of the
form: in the other slot the value differs.  Its automorphism fixes `x` and sends the other
generator `y` to `x^(±1) y`. -/
theorem exists_isJohnsonTensor_slot : ∃ (S : OneBoundary 1)
    (b : FreeGroupBasis (Fin 1 ⊕ Fin 1) (FundamentalGroup S.carrier S.basepoint))
    (σ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (0 + 1))),
    S.IsJohnsonTensor b 0 σ (Finsupp.single (Sum.inl 0) 1 ⊗ₜ[ℤ] FreeLieAlgebra.of ℤ (Sum.inl 0)) ∧
    ∀ τ ω Φ, S.IsJohnsonHom 0 σ τ → S.IsIntersectionForm ω → b.IsLieClassEquiv 0 Φ →
      ∃ h, ω h (S.homologyClass (b (Sum.inl 0))) ≠ ω (S.homologyClass (b (Sum.inl 0))) h ∧
        (Φ (τ h) : FreeLieAlgebra ℤ (Fin 1 ⊕ Fin 1)) =
          ω (S.homologyClass (b (Sum.inl 0))) h • FreeLieAlgebra.of ℤ (Sum.inl 0) := by
  obtain ⟨S, -, -⟩ := exists_holedTorus
  obtain ⟨γ, hx, e, hγ, hrange, he⟩ := S.exists_boundaryBasis
  obtain ⟨ω, k, hk, hω, hval, -⟩ := S.exists_isIntersectionForm_symplectic hγ hrange hx e he
  obtain ⟨h1, -, h3, -⟩ := symplecticSum_single_apply (g := 1) 0 0
  let b : FreeGroupBasis (Fin 1 ⊕ Fin 1) (FundamentalGroup S.carrier S.basepoint) :=
    FreeGroupBasis.ofRepr e
  let v : ℤ → Fin 1 ⊕ Fin 1 → FundamentalGroup S.carrier S.basepoint := fun c =>
    Sum.elim (fun i => b (Sum.inl i)) fun i => b (Sum.inl i) ^ c * b (Sum.inr i)
  let f : ℤ → FundamentalGroup S.carrier S.basepoint →* FundamentalGroup S.carrier S.basepoint :=
    fun c => b.lift (v c)
  have hfb : ∀ c x, f c (b x) = v c x := fun c x => by
    change FreeGroup.lift (v c) (b.repr (b x)) = _
    rw [b.repr_apply_coe, FreeGroup.lift_apply_of]
  have hf : ∀ c, (f c).comp (f (-c)) = MonoidHom.id _ := fun c => b.ext_hom _ _ fun i => by
    rw [MonoidHom.comp_apply, hfb]
    rcases i with i | i
    · exact hfb c _
    · change f c (b (Sum.inl i) ^ (-c) * b (Sum.inr i)) = _
      rw [map_mul, map_zpow, hfb, hfb]
      change b (Sum.inl i) ^ (-c) * (b (Sum.inl i) ^ c * b (Sum.inr i)) = b (Sum.inr i)
      rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
  let a : MulAut (FundamentalGroup S.carrier S.basepoint) :=
    MonoidHom.toMulEquiv (f k) (f (-k)) (by simpa only [neg_neg] using hf (-k)) (hf k)
  obtain ⟨τ, hτ, -⟩ := (existsUnique_isJohnsonHom_iff S 0 (quotientAut S a (0 + 1))).2
    fun _ _ _ => Subgroup.mem_top _
  obtain ⟨Φ, hΦ, -⟩ := b.exists_isLieClassEquiv 0
  let u : FreeLieAlgebra.gradedPart ℤ (Fin 1 ⊕ Fin 1) (0 + 1) :=
    ⟨FreeLieAlgebra.of ℤ (Sum.inl 0), FreeLieAlgebra.of_mem_gradedPart_one _⟩
  let y : Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) 0 :=
    ⟨QuotientGroup.mk (b (Sum.inl 0)), ⟨_, Subgroup.mem_top _, rfl⟩⟩
  have hy : Φ (Additive.ofMul y) = u :=
    Subtype.ext (hΦ (FreeMagma.of (Sum.inl 0)) y rfl rfl)
  have hwl : τ (S.homologyClass (b (Sum.inl 0))) = 0 := by
    refine Additive.toMul.injective (Subtype.ext ?_)
    rw [(isJohnsonHom_iff S 0 _ τ).1 hτ _ (b (Sum.inl 0))
      (congrArg QuotientGroup.mk (hfb k _)), mul_inv_cancel, QuotientGroup.mk_one, toMul_zero,
      OneMemClass.coe_one]
  have hwr : τ (S.homologyClass (b (Sum.inr 0))) = k • Additive.ofMul y := by
    refine Additive.toMul.injective (Subtype.ext ?_)
    rw [(isJohnsonHom_iff S 0 _ τ).1 hτ _ (b (Sum.inl 0) ^ k * b (Sum.inr 0))
      (congrArg QuotientGroup.mk (hfb k _)), mul_inv_cancel_right, toMul_zsmul, toMul_ofMul,
      SubgroupClass.coe_zpow, QuotientGroup.mk_zpow]
  have hv : ∀ h, (Φ (τ h) : FreeLieAlgebra ℤ (Fin 1 ⊕ Fin 1)) =
      ω (S.homologyClass (b (Sum.inl 0))) h • FreeLieAlgebra.of ℤ (Sum.inl 0) := by
    intro h
    refine (DFunLike.congr_fun (f := (FreeLieAlgebra.gradedPart ℤ (Fin 1 ⊕ Fin 1)
        (0 + 1)).subtype.toAddMonoidHom.comp (Φ.toAddMonoidHom.comp τ))
      (g := ((LinearMap.toSpanSingleton ℤ _ (FreeLieAlgebra.of ℤ (Sum.inl 0))).comp
        (ω (S.homologyClass (b (Sum.inl 0))))).toAddMonoidHom)
      (addMonoidHom_ext_homologyClass b fun x => ?_) h)
    obtain i | i := x <;> obtain rfl := Subsingleton.elim i 0
    · change (Φ (τ (S.homologyClass (b (Sum.inl 0)))) : FreeLieAlgebra ℤ (Fin 1 ⊕ Fin 1)) =
        ω (S.homologyClass (b (Sum.inl 0))) (S.homologyClass (b (Sum.inl 0))) • _
      rw [hwl, map_zero, show ω (S.homologyClass (b (Sum.inl 0)))
        (S.homologyClass (b (Sum.inl 0))) = 0 from (hval _ _).trans (by rw [h3, mul_zero]),
        zero_smul]
      rfl
    · change (Φ (τ (S.homologyClass (b (Sum.inr 0)))) : FreeLieAlgebra ℤ (Fin 1 ⊕ Fin 1)) =
        ω (S.homologyClass (b (Sum.inl 0))) (S.homologyClass (b (Sum.inr 0))) • _
      rw [hwr, map_zsmul, hy, show ω (S.homologyClass (b (Sum.inl 0)))
        (S.homologyClass (b (Sum.inr 0))) = k from
          (hval _ _).trans (by rw [h1, if_pos rfl, mul_one])]
      rfl
  refine ⟨S, b, quotientAut S a (0 + 1), ⟨τ, ω, Φ, hτ, hω, hΦ,
    ⟨Finsupp.single (Sum.inl 0) 1 ⊗ₜ[ℤ] u, LinearMap.lTensor_tmul _ _ _ _⟩, fun h => ?_⟩,
    fun τ' ω' Φ' hτ' hω' hΦ' => ?_⟩
  · rw [hv, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, LinearMap.comp_apply,
      basisClass_single, LinearMap.BilinForm.flip_apply, pow_zero, one_smul]
  · rw [hτ'.eq hτ, hω.eq hω', hΦ'.eq hΦ]
    refine ⟨S.homologyClass (b (Sum.inr 0)), fun h => ?_, hv _⟩
    rw [(isIntersectionForm_unique S hω hω).2, neg_eq_self] at h
    rw [show ω (S.homologyClass (b (Sum.inl 0))) (S.homologyClass (b (Sum.inr 0))) = k from
      (hval _ _).trans (by rw [h1, if_pos rfl, mul_one])] at h
    simp [h] at hk

/-- The negative of that tensor is none: the form and the isomorphism are fixed, not free up to
sign. -/
theorem exists_not_isJohnsonTensor_neg : ∃ (S : OneBoundary 1)
    (b : FreeGroupBasis (Fin 1 ⊕ Fin 1) (FundamentalGroup S.carrier S.basepoint))
    (σ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (0 + 1)))
    (t : ((Fin 1 ⊕ Fin 1) →₀ ℤ) ⊗[ℤ] FreeLieAlgebra ℤ (Fin 1 ⊕ Fin 1)),
    S.IsJohnsonTensor b 0 σ t ∧ ¬S.IsJohnsonTensor b 0 σ (-t) := by
  obtain ⟨S, b, σ, ht, -⟩ := exists_isJohnsonTensor_slot
  refine ⟨S, b, σ, _, ht, fun hn => ?_⟩
  obtain ⟨τ, _, _, hτ, -⟩ := id ht
  have he := ((existsUnique_isJohnsonTensor_iff S b 0 σ).2 ⟨τ, hτ⟩).unique hn ht
  rw [neg_eq_iff_add_eq_zero] at he
  set χ : ((Fin 1 ⊕ Fin 1) →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.lapply (Sum.inl 0)
  have h2 : FreeLieAlgebra.contract χ
      (Finsupp.single (Sum.inl 0) 1 ⊗ₜ[ℤ] FreeLieAlgebra.of ℤ (Sum.inl 0)) +
      FreeLieAlgebra.contract χ
        (Finsupp.single (Sum.inl 0) 1 ⊗ₜ[ℤ] FreeLieAlgebra.of ℤ (Sum.inl 0)) = 0 := by
    have h := congrArg (TensorProduct.lid ℤ (FreeLieAlgebra ℤ (Fin 1 ⊕ Fin 1)))
      (congrArg (LinearMap.rTensor (FreeLieAlgebra ℤ (Fin 1 ⊕ Fin 1)) χ) he)
    exact ((congrArg _ (map_add _ _ _)).trans (map_add _ _ _)).symm.trans
      (h.trans ((congrArg _ (map_zero _)).trans (map_zero _)))
  rw [FreeLieAlgebra.contract_tmul, show χ (Finsupp.single (Sum.inl 0) 1) = 1 from
    Finsupp.single_eq_same] at h2
  exact two_ne_zero (eq_zero_of_smul_of_eq_zero
    (((add_smul 1 1 _).trans h2 : ((1 : ℤ) + 1) • FreeLieAlgebra.of ℤ (Sum.inl 0 : Fin 1 ⊕ Fin 1) = 0)))

/-- A mapping class in the `k`-th term, `k ≥ 1`, has in some basis exactly one tensor; it lies in
`D_k(H)` and vanishes exactly in the next term. -/
theorem existsUnique_isJohnsonTensor_piMap {k : ℕ} (hk : 1 ≤ k) {φ : S.homeoGroup}
    (hφ : S.InJohnsonTerm k φ) :
    ∃ (b : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup S.carrier S.basepoint)) (t : _),
      S.IsJohnsonTensor b k (quotientAut S (S.piMap (QuotientGroup.mk φ)).1 (k + 1)) t ∧
      (∀ t', S.IsJohnsonTensor b k (quotientAut S (S.piMap (QuotientGroup.mk φ)).1 (k + 1)) t' →
        t' = t) ∧
      t ∈ FreeLieAlgebra.bracketKernelB ℤ (Fin (2 * g)) (k + 1) ∧
          (t = 0 ↔ S.InJohnsonTerm (k + 1) φ) := by
  obtain ⟨ω, b, Φ, τ, t, hτ, ht, -, hm, hz⟩ := S.exists_isJohnsonPairTensor_piMap hk hφ
  have hτ' := (isJohnsonHom_quotientAut S _ k τ).2 hτ
  have hs : (-1 : ℤ) ^ k • (-1 : ℤ) ^ k • t = t := by
    rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  have h1 := (isJohnsonTensor_iff_pairTensor hτ' ht.1.1 ht.1.2 _).2 (hs.symm ▸ ht)
  refine ⟨b, _, h1, fun t' ht' =>
    ((existsUnique_isJohnsonTensor_iff S b k _).2 ⟨τ, hτ'⟩).unique ht' h1,
    zsmul_mem hm _, Iff.trans ⟨fun h => ?_, fun h => by rw [h, smul_zero]⟩ hz⟩
  rw [← hs, h, smul_zero]

/-- The twist along the boundary of the holed torus has a tensor other than zero in `D_2(H)`. -/
theorem exists_isJohnsonTensor_piMap_ne_zero :
    ∃ (S : OneBoundary 1) (φ : S.homeoGroup)
      (b : FreeGroupBasis (Fin (2 * 1)) (FundamentalGroup S.carrier S.basepoint))
      (t : (Fin (2 * 1) →₀ ℤ) ⊗[ℤ] FreeLieAlgebra ℤ (Fin (2 * 1))),
      S.InJohnsonTerm 2 φ ∧
      S.IsJohnsonTensor b 2 (quotientAut S (S.piMap (QuotientGroup.mk φ)).1 (2 + 1)) t ∧
      t ∈ FreeLieAlgebra.bracketKernelB ℤ (Fin (2 * 1)) (2 + 1) ∧ t ≠ 0 := by
  obtain ⟨S, φ, -, h2, h3, -⟩ := Surface.OneBoundary.exists_inJohnsonTerm_two
  obtain ⟨b, t, ht, -, hm, hz⟩ := existsUnique_isJohnsonTensor_piMap S one_le_two h2
  exact ⟨S, φ, b, t, h2, ht, hm, fun h => h3 (hz.1 h)⟩

/-- In a symplectic basis `(xᵢ, yᵢ)` the tensor is `∑ xᵢ ⊗ τ(yᵢ) - yᵢ ⊗ τ(xᵢ)`, the sign of the
basis being `ε`. -/
theorem isJohnsonTensor_coordinates {k : ℕ}
    {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    {Φ : Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k) ≃+
      FreeLieAlgebra.gradedPart ℤ X (k + 1)}
    {e : Fin g ⊕ Fin g ≃ X} {ε : ℤ} (hb : IsSymplecticBasis b ω e ε) (hI : S.IsIntersectionForm ω)
    (hL : b.IsLieClassEquiv k Φ)
    {σ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 1))}
    {τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)}
    (hτ : S.IsJohnsonHom k σ τ) :
    S.IsJohnsonTensor b k σ ((-1 : ℤ) ^ k • ε • ∑ i,
      (Finsupp.single (e (.inl i)) (1 : ℤ) ⊗ₜ[ℤ]
          (Φ (τ (S.homologyClass (b (e (.inr i))))) : FreeLieAlgebra ℤ X) -
        Finsupp.single (e (.inr i)) (1 : ℤ) ⊗ₜ[ℤ]
          (Φ (τ (S.homologyClass (b (e (.inl i))))) : FreeLieAlgebra ℤ X))) := by
  classical
  rw [isJohnsonTensor_iff_pairTensor hτ hI hL, smul_smul ((-1 : ℤ) ^ k), ← mul_pow, neg_one_mul,
    neg_neg, one_pow, one_smul]
  refine ⟨⟨hI, hL⟩, FreeLieAlgebra.smul_sum_sub_mem_range (FreeLieAlgebra.gradedPart ℤ X (k + 1)) ε
    (fun i => e (.inl i)) (fun i => e (.inr i)) (fun i => Φ (τ (S.homologyClass (b (e (.inr i))))))
    (fun i => Φ (τ (S.homologyClass (b (e (.inl i)))))), fun h => ?_⟩
  let L : X → FreeLieAlgebra ℤ X := fun x => (Φ (τ (S.homologyClass (b x))) : FreeLieAlgebra ℤ X)
  refine (FreeLieAlgebra.contract_smul_sum_sub ((ω.flip h).comp (S.basisClass b)) ε
    (fun i => e (.inl i)) (fun i => e (.inr i)) (fun i => L (e (.inr i)))
    (fun i => L (e (.inl i)))).trans ?_
  let lhs : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] FreeLieAlgebra ℤ X :=
    ε • ∑ i, ((LinearMap.toSpanSingleton ℤ _ (L (e (.inr i)))).comp
        (ω (S.homologyClass (b (e (.inl i))))) -
      (LinearMap.toSpanSingleton ℤ _ (L (e (.inl i)))).comp
        (ω (S.homologyClass (b (e (.inr i))))))
  let rhs : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+ FreeLieAlgebra ℤ X :=
    (FreeLieAlgebra.gradedPart ℤ X (k + 1)).subtype.toAddMonoidHom.comp
      (Φ.toAddMonoidHom.comp τ)
  have hlr : lhs.toAddMonoidHom = rhs := by
    refine addMonoidHom_ext_homologyClass b fun x => ?_
    change lhs (S.homologyClass (b x)) = L x
    simp only [lhs, LinearMap.smul_apply, LinearMap.sum_apply]
    obtain ⟨j | j, rfl⟩ := e.surjective x
    · rw [Finset.sum_eq_single j]
      · simp [hb.inl_inl, hb.inr_inl, smul_smul, hb.sign_mul_self]
      · intro i _ hij
        simp [hb.inl_inl, hb.inr_inl, hij]
      · simp
    · rw [Finset.sum_eq_single j]
      · simp [hb.inr_inr, hb.inl_inr, smul_smul, hb.sign_mul_self]
      · intro i _ hij
        simp [hb.inr_inr, hb.inl_inr, hij]
      · simp
  refine Eq.trans ?_ (DFunLike.congr_fun hlr h)
  simp only [lhs, LinearMap.toAddMonoidHom_coe, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
    LinearMap.BilinForm.flip_apply, basisClass_single]
  rfl

/-- The class in `π` of the commutator of two loops composed as paths, modulo `Γ_3`, is the
commutator of their classes in the opposite order. -/
theorem mk_path_commutator (γ δ : Path S.basepoint S.basepoint) :
    (QuotientGroup.mk (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (((γ.trans δ).trans γ.symm).trans δ.symm))) : FundamentalGroup S.carrier S.basepoint ⧸
        (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (1 + 1)) =
      QuotientGroup.mk ⁅FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)⁆ := by
  set a := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)
  set c := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  rw [show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (((γ.trans δ).trans γ.symm).trans δ.symm)) = a⁻¹ * (c⁻¹ * (a * c)) from rfl,
    show a⁻¹ * (c⁻¹ * (a * c)) = (c * a)⁻¹ * ⁅a, c⁆ * (c * a) by
      rw [commutatorElement_def]; group, QuotientGroup.mk_mul, QuotientGroup.mk_mul]
  have hm : (QuotientGroup.mk ⁅a, c⁆ : FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (1 + 1)) ∈
      Subgroup.center _ :=
    Group.lowerCentralPiece_le_center 1 ((Group.mk_mem_lowerCentralPiece_iff 1 _).2 (by
      rw [Subgroup.top_lowerCentralSeries_one]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)))
  rw [Subgroup.mem_center_iff.1 hm, mul_assoc, ← QuotientGroup.mk_mul, inv_mul_cancel,
    QuotientGroup.mk_one, mul_one]

/-- **The sign of the tensor.**  If the homomorphism of degree `1` takes `h` to the class of the
commutator of the loops of two basis elements composed as paths, first `x`, then `y`, then their
reverses, the tensor contracts at `h` to `⁅x, y⁆`. -/
theorem isJohnsonTensor_path_commutator
    {σ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (1 + 1))}
    {t : (X →₀ ℤ) ⊗[ℤ] FreeLieAlgebra ℤ X} (ht : S.IsJohnsonTensor b 1 σ t)
    {i j : X} {γ δ : Path S.basepoint S.basepoint}
    (hi : b i = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
    (hj : b j = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))
    {τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) 1)}
    {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    (hτ : S.IsJohnsonHom 1 σ τ) (hω : S.IsIntersectionForm ω)
    {h : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)}
    (hh : ((τ h).toMul : FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (1 + 1)) =
      QuotientGroup.mk (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (((γ.trans δ).trans γ.symm).trans δ.symm)))) :
    TensorProduct.lid ℤ (FreeLieAlgebra ℤ X)
        (LinearMap.rTensor (FreeLieAlgebra ℤ X) ((ω.flip h).comp (S.basisClass b)) t) =
      ⁅FreeLieAlgebra.of ℤ i, FreeLieAlgebra.of ℤ j⁆ := by
  obtain ⟨τ', ω', Φ, hτ', hω', hΦ, -, hc⟩ := ht
  rw [hτ'.eq hτ, hω.eq hω'] at hc
  rw [mk_path_commutator S, ← hi, ← hj] at hh
  rw [hc h, pow_one, neg_one_smul,
    show (Φ (τ h) : FreeLieAlgebra ℤ X) = ⁅FreeLieAlgebra.of ℤ j, FreeLieAlgebra.of ℤ i⁆ from
      hΦ (FreeMagma.of j * FreeMagma.of i) (τ h).toMul rfl hh, lie_skew]

/-- On the holed torus the conjugation by a generator `y` is such an automorphism: it has a
homomorphism, which takes a class to the commutator of paths of the other generator with `y`, and
a tensor. -/
theorem exists_isJohnsonTensor_path_commutator : ∃ (S : OneBoundary 1)
    (b : FreeGroupBasis (Fin (2 * 1)) (FundamentalGroup S.carrier S.basepoint))
    (σ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (1 + 1)))
    (t : (Fin (2 * 1) →₀ ℤ) ⊗[ℤ] FreeLieAlgebra ℤ (Fin (2 * 1)))
    (i j : Fin (2 * 1)) (γ δ : Path S.basepoint S.basepoint),
    i ≠ j ∧ b i = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ∧
      b j = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) ∧
      S.IsJohnsonTensor b 1 σ t ∧
      ∀ τ ω, S.IsJohnsonHom 1 σ τ → S.IsIntersectionForm ω → ∃ h,
        ((τ h).toMul : FundamentalGroup S.carrier S.basepoint ⧸
          (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (1 + 1)) =
          QuotientGroup.mk (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            (((γ.trans δ).trans γ.symm).trans δ.symm))) ∧
        TensorProduct.lid ℤ (FreeLieAlgebra ℤ (Fin (2 * 1)))
            (LinearMap.rTensor (FreeLieAlgebra ℤ (Fin (2 * 1)))
              ((ω.flip h).comp (S.basisClass b)) t) =
          ⁅FreeLieAlgebra.of ℤ i, FreeLieAlgebra.of ℤ j⁆ := by
  obtain ⟨S, -, -⟩ := exists_holedTorus
  obtain ⟨b⟩ := S.nonempty_freeGroupBasis
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath (b 1))
  obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath (b 0))
  have hi : b 1 = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) :=
    congrArg FundamentalGroup.fromPath hγ.symm
  have hj : b 0 = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) :=
    congrArg FundamentalGroup.fromPath hδ.symm
  let σ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (1 + 1)) :=
    MulAut.conj (QuotientGroup.mk (b 0))
  obtain ⟨τ, hτ, -⟩ := (existsUnique_isJohnsonHom_iff S 1 σ).2 fun x w hw => by
    rw [MulAut.conj_apply, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
      QuotientGroup.eq] at hw
    have h1 := Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ 1) hw
    rw [Subgroup.top_lowerCentralSeries_one] at h1 ⊢
    have h2 : ⁅b 0, x⁆ ∈ commutator (FundamentalGroup S.carrier S.basepoint) :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have h3 := mul_mem h2 (Subgroup.Normal.conj_mem inferInstance _ h1 x)
    rw [commutatorElement_def] at h3
    convert h3 using 1
    group
  obtain ⟨t, ht, -⟩ := (existsUnique_isJohnsonTensor_iff S b 1 σ).2 ⟨τ, hτ⟩
  refine ⟨S, b, σ, t, 1, 0, γ, δ, by decide, hi, hj, ht, fun τ' ω hτ' hω => ?_⟩
  have hv : ((τ' (S.homologyClass (b 1))).toMul : FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (1 + 1)) =
      QuotientGroup.mk (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (((γ.trans δ).trans γ.symm).trans δ.symm))) := by
    rw [mk_path_commutator S, ← hi, ← hj, (isJohnsonHom_iff S 1 σ τ').1 hτ' _
      (b 0 * b 1 * (b 0)⁻¹) rfl, commutatorElement_def]
  exact ⟨_, hv, isJohnsonTensor_path_commutator S b ht hi hj hτ' hω hv⟩

end Surface.OneBoundary.Sanity

end
