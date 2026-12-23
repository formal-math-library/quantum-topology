/-
Tests of the action of pointed mapping classes and of the null sets of representations.
-/
import Canon.FurtherTheorems.PickrellXia
import Canon.AlgebraicGeometry.CharacterVariety.OutAction
import Canon.Lemmas.FundamentalGroup.TorusMonomial
import Canon.Lemmas.Goldman.Representation.PermThree
import Canon.Lemmas.FurtherTheorems.PickrellXia.CircleAngles
import Canon.Lemmas.FurtherTheorems.PickrellXia.OpenSets
import Canon.Lemmas.FurtherTheorems.PickrellXia.SingularTriple
import Canon.Lemmas.Surface.TorusHomeoTwist
import Canon.Surface.HomeoModOuterAction
import Canon.Surface.Homeotopy.Push
import Canon.Surface.Homeotopy.Sanity

/-!
# Tests for pointed mapping classes and the Lebesgue class of representations
-/

noncomputable section

namespace FurtherTheorems.PickrellXia.Sanity

open scoped Manifold ContDiff Topology
open Surface
open CharacterVariety (HomConj outAction)

section Action

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  (o : Manifold.Orientation I S) (x : S)

/-- A constant path does not change the class of a loop. -/
theorem mk_refl_trans {S : Type*} [TopologicalSpace S] {x z : S} (h : z = x) (p : Path z z) :
    FundamentalGroup.Concat.mk (((Path.refl x).cast h rfl).symm.trans
      (p.trans ((Path.refl x).cast h rfl))) = .mk (p.cast h.symm h.symm) := by
  subst h
  refine Homeomorph.concatMk_eq_concatMk ?_
  simp [Path.Homotopic.Quotient.mk_trans]

/-- The automorphism of a pointed mapping class is the one that its homeomorphism induces along the
constant path. -/
theorem fundamentalGroupAction_mk (f : homeoGroup o {x}) :
    fundamentalGroupAction o x (HomeoMod.mk f) =
      (f : S ≃ₜ S).mulAutFundamentalGroup ((Path.refl x).cast (apply_eq_self f.2) rfl) := by
  refine MulEquiv.ext fun y => ?_
  obtain ⟨a, rfl⟩ := mk_surjective y
  exact (loopAut_mk _ (apply_eq_self f.2) a).trans
    ((Homeomorph.mulAutFundamentalGroup_concatMk _ _ a).trans (mk_refl_trans _ _)).symm

/-- Without the marked point the mapping class acts by the outer class of the automorphism. -/
theorem outerAction_forget [PathConnectedSpace S] (φ : HomeoMod o {x}) :
    HomeoMod.outerAction o x (HomeoMod.forget o {x} φ) =
      QuotientGroup.mk (fundamentalGroupAction o x φ) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  exact (Homeomorph.toOuterMulAut_eq_mk x (f : S ≃ₜ S) _).trans
    (congrArg _ (fundamentalGroupAction_mk o x f).symm)

/-- Going around a loop `q` that ends with a constant path conjugates by its class. -/
theorem mk_symm_trans {S : Type*} [TopologicalSpace S] {x z : S} (h : z = x) (p : Path x z)
    (q a : Path x x) (hq : ∀ t, q t = p t) :
    FundamentalGroup.Concat.mk ((p.trans ((Path.refl x).cast h rfl)).symm.trans
      (a.trans (p.trans ((Path.refl x).cast h rfl)))) = (.mk q)⁻¹ * .mk a * .mk q := by
  subst h
  obtain rfl : q = p := by ext t; exact hq t
  refine Homeomorph.concatMk_eq_concatMk ?_
  simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

/-- **Pushes act by conjugation**: dragging the base point around a loop of class `γ` acts on the
fundamental group as the inner automorphism of `γ⁻¹`. -/
theorem fundamentalGroupAction_of_isPush {γ : FundamentalGroup S x} {φ : HomeoMod o {x}}
    (h : HomeoMod.IsPush o x γ φ) :
    fundamentalGroupAction o x φ = MulAut.conj (MulOpposite.op γ)⁻¹ := by
  obtain ⟨F, hFc, hFb, hF0, h1, q, hq, rfl, rfl⟩ := h
  let h : ContinuousMap.Homotopy ((1 : S ≃ₜ S) : C(S, S)) (F 1 : C(S, S)) :=
    { toFun := fun p => F p.1 p.2
      continuous_toFun := hFc
      map_zero_left := fun y => by rw [hF0]; rfl
      map_one_left := fun y => rfl }
  refine (fundamentalGroupAction_mk o x ⟨F 1, h1⟩).trans
    ((Homeomorph.mulAutFundamentalGroup_of_homotopy h _).symm.trans (MulEquiv.ext fun y => ?_))
  obtain ⟨a, rfl⟩ := mk_surjective y
  refine (Homeomorph.mulAutFundamentalGroup_concatMk _ _ a).trans
    ((mk_symm_trans (apply_eq_self h1) (h.evalAt x) q a hq).trans ?_)
  rw [MulAut.conj_apply, inv_inv]
  rfl

/-- On the torus a homeomorphism `(a, b) ↦ (aᵖ b^q, aʳ bᵗ)` acts on `π₁ = ℤ²` by the matrix with
rows `(p, q)` and `(r, t)`. -/
theorem torusEquiv_fundamentalGroupAction
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (f : homeoGroup o {((1, 1) : Circle × Circle)}) (p q r t : ℤ)
    (hf : ∀ a b : Circle, (f : Circle × Circle ≃ₜ Circle × Circle) (a, b) =
      (a ^ p * b ^ q, a ^ r * b ^ t)) (y : FundamentalGroup.Concat (Circle × Circle) (1, 1)) :
    FundamentalGroup.torusEquiv 1 1 (fundamentalGroupAction o _ (HomeoMod.mk f) y).unop =
      ((FundamentalGroup.torusEquiv 1 1 y.unop).1 ^ p *
          (FundamentalGroup.torusEquiv 1 1 y.unop).2 ^ q,
        (FundamentalGroup.torusEquiv 1 1 y.unop).1 ^ r *
          (FundamentalGroup.torusEquiv 1 1 y.unop).2 ^ t) := by
  rw [fundamentalGroupAction_mk]
  obtain ⟨f, h⟩ := f
  exact (FundamentalGroup.torusEquiv_mulEquivOfPath (z := (f (1, 1)).1) (w := (f (1, 1)).2)
    ((Path.refl (1, 1)).cast (apply_eq_self h) rfl) _).trans
      (FundamentalGroup.torusEquiv_map_monomial
        (f : C(Circle × Circle, Circle × Circle)) p q r t hf 1 1 y.unop)

/-- **A value**: the linear map of a matrix of `SL(2, ℤ)` is an orientation-preserving homeomorphism
of the torus that fixes the base point `(1, 1)`, and its class acts on `π₁ = ℤ²` by that matrix, not
by its inverse or its transpose. -/
theorem fundamentalGroupAction_torus
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))
    (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∃ f : homeoGroup o {((1, 1) : Circle × Circle)},
      (∀ a b : Circle, (f : Circle × Circle ≃ₜ Circle × Circle) (a, b) =
        (a ^ A.1 0 0 * b ^ A.1 0 1, a ^ A.1 1 0 * b ^ A.1 1 1)) ∧
      ∀ y, FundamentalGroup.torusEquiv 1 1 (fundamentalGroupAction o _ (HomeoMod.mk f) y).unop =
        ((FundamentalGroup.torusEquiv 1 1 y.unop).1 ^ A.1 0 0 *
            (FundamentalGroup.torusEquiv 1 1 y.unop).2 ^ A.1 0 1,
          (FundamentalGroup.torusEquiv 1 1 y.unop).1 ^ A.1 1 0 *
            (FundamentalGroup.torusEquiv 1 1 y.unop).2 ^ A.1 1 1) := by
  refine ⟨⟨Torus.slDiffeo o A, (HomeotopySanity.mem_homeoGroup_singleton_iff o _ _).2
    ⟨diffeoGroup_le_homeoGroup ∅ (Torus.slDiffeo o A).2, ?_⟩⟩, fun a b => ?_,
    torusEquiv_fundamentalGroupAction o _ _ _ _ _ fun a b => ?_⟩
  · rw [Torus.slDiffeo_apply]
    simp
  · exact Torus.slDiffeo_apply o A (a, b)
  · exact Torus.slDiffeo_apply o A (a, b)

variable {G : Type*} [Group G] (φ : FundamentalGroup.Concat S x →* G)

/-- **The action on representations**: the class of `f` carries a representation `φ` to the one with
value `φ [f⁻¹ ∘ a]` at the class of a loop `a`. -/
theorem comp_fundamentalGroupAction_mk (f : homeoGroup o {x}) (a : Path x x) :
    φ.comp (fundamentalGroupAction o x (HomeoMod.mk f)⁻¹).toMonoidHom (.mk a) =
      φ (.mk ((a.map (f : S ≃ₜ S).symm.continuous).cast
        ((f : S ≃ₜ S).symm_apply_eq.2 (apply_eq_self f.2).symm).symm
        ((f : S ≃ₜ S).symm_apply_eq.2 (apply_eq_self f.2).symm).symm)) :=
  congrArg φ (loopAut_mk (f : S ≃ₜ S).symm _ a)

/-- Pointed mapping classes act on representations from the left. -/
theorem comp_fundamentalGroupAction_mul (f g : HomeoMod o {x}) :
    φ.comp (fundamentalGroupAction o x (f * g)⁻¹).toMonoidHom =
      (φ.comp (fundamentalGroupAction o x g⁻¹).toMonoidHom).comp
        (fundamentalGroupAction o x f⁻¹).toMonoidHom := by
  rw [mul_inv_rev, map_mul]
  rfl

/-- **The action on the moduli space**: conjugate representations have conjugate images, and on
conjugacy classes a pointed mapping class acts as the mapping class without the marked point. -/
theorem mk_comp_fundamentalGroupAction [PathConnectedSpace S] (f : HomeoMod o {x}) :
    HomConj.mk (φ.comp (fundamentalGroupAction o x f⁻¹).toMonoidHom) =
      outAction (HomeoMod.outerAction o x (HomeoMod.forget o {x} f)) (HomConj.mk φ) := by
  rw [outerAction_forget, map_inv]
  rfl

/-- **Pushes conjugate representations**: dragging the base point around a loop of class `γ`
conjugates a representation by its value at `γ`, and so fixes its class. -/
theorem comp_fundamentalGroupAction_of_isPush {γ : FundamentalGroup S x} {f : HomeoMod o {x}}
    (h : HomeoMod.IsPush o x γ f) :
    φ.comp (fundamentalGroupAction o x f⁻¹).toMonoidHom =
      (MulAut.conj (φ (MulOpposite.op γ))).toMonoidHom.comp φ := by
  ext y
  rw [map_inv, fundamentalGroupAction_of_isPush o x h, ← map_inv, inv_inv]
  simp

/-- A mapping class acts continuously on the space of representations. -/
theorem continuous_comp_fundamentalGroupAction [TopologicalSpace G] (f : HomeoMod o {x}) :
    Continuous[Goldman.homTopology _ _, Goldman.homTopology _ _]
      fun φ : FundamentalGroup.Concat S x →* G =>
        φ.comp (fundamentalGroupAction o x f⁻¹).toMonoidHom := by
  let _ := Goldman.homTopology (FundamentalGroup.Concat S x) G
  exact continuous_induced_rng.2 (continuous_pi fun y =>
    (continuous_apply (fundamentalGroupAction o x f⁻¹ y)).comp
      (continuous_induced_dom (f := fun φ : FundamentalGroup.Concat S x →* G => ⇑φ)))

end Action

section Null

open MeasureTheory TopologicalSpace Goldman
open scoped Quaternion

section Ideal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {π : Type*} [Group π]

/-- A subset of a null set is null. -/
theorem isLebesgueNull_mono {A B : Set (π →* G)} (h : A ⊆ B) (hB : IsLebesgueNull I B) :
    IsLebesgueNull I A := fun n V ψ hψ hs =>
  measure_mono_null (Set.image_mono (Set.preimage_mono h)) (hB n V ψ hψ hs)

/-- A countable union of null sets is null. -/
theorem isLebesgueNull_iUnion {ι : Type*} [Countable ι] {A : ι → Set (π →* G)}
    (h : ∀ i, IsLebesgueNull I (A i)) : IsLebesgueNull I (⋃ i, A i) := fun n V ψ hψ hs => by
  rw [Set.preimage_iUnion, Set.image_iUnion]
  exact measure_iUnion_null fun i => h i n V ψ hψ hs

end Ideal

/-- **One parametrisation suffices**: representations in the range of a parametrisation by
nonsingular ones are null exactly when their parameters are. -/
theorem isLebesgueNull_iff_of_subset_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type*} [Group π] {n : ℕ} {V : Opens (EuclideanSpace ℝ (Fin n))}
    {ψ : V → (π →* G)} (hψ : IsLocalParametrization 𝓘(ℝ, E) ψ)
    (hs : ∀ y, IsSmoothPoint 𝓘(ℝ, E) (ψ y)) {A : Set (π →* G)} (hA : A ⊆ Set.range ψ) :
    IsLebesgueNull 𝓘(ℝ, E) A ↔ volume (Subtype.val '' (ψ ⁻¹' A)) = 0 :=
  ⟨fun h => h _ _ _ hψ hs, fun h _ _ _ hχ _ => volume_preimage_eq_zero hψ hχ hA h⟩

/-- **Values**: a representation of the surface group in the circle is given by the angles of its
values at the `2 g` generators, and a set of representations is null exactly when the set of their
angles is a Lebesgue null set. -/
theorem isLebesgueNull_circle_iff {g : ℕ} (A : Set (SurfaceGroup g →* Circle)) :
    IsLebesgueNull (𝓡 1) A ↔ volume {θ : Fin g ⊕ Fin g → ℝ |
      ∃ φ ∈ A, ∀ i, φ (PresentedGroup.of i) = Circle.exp (θ i)} = 0 := by
  have h : {θ : Fin g ⊕ Fin g → ℝ | ∃ φ ∈ A, ∀ i, φ (PresentedGroup.of i) = Circle.exp (θ i)} =
      {θ | character θ ∈ A} := by
    ext θ
    refine ⟨fun ⟨φ, hφ, hθ⟩ => ?_, fun hθ => ⟨_, hθ, character_of θ⟩⟩
    have h : φ = character θ := PresentedGroup.ext fun i => (hθ i).trans (character_of θ i).symm
    rwa [h] at hφ
  rw [h]
  exact ⟨fun h => volume_angles_eq_zero fun k => h _ _ _ (isLocalParametrization_angleParam _)
    fun _ => isSmoothPoint_circle _, fun h _ _ _ hψ _ => volume_preimage_eq_zero_of_angles hψ h⟩

/-- **Null sets have no interior**: for a closed surface of genus at least two and a compact
connected Lie group every non-empty open set contains representations outside a given null set. -/
theorem not_subset_of_isLebesgueNull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [ConnectedSpace K] [ChartedSpace E K] [Group K] [LieGroup 𝓘(ℝ, E) ∞ K] {g : ℕ} (hg : 2 ≤ g)
    {A O : Set (SurfaceGroup g →* K)} (hA : IsLebesgueNull 𝓘(ℝ, E) A)
    (hO : IsOpen[homTopology _ _] O) (hne : O.Nonempty) : ¬ O ⊆ A := fun h => by
  obtain ⟨n, V, ψ, ⟨y⟩, hψ, hs⟩ :=
    exists_isLocalParametrization_mem (E := E) hg (MulEquiv.refl _) hO hne
  have h1 := hA n V ψ hψ fun z => (hs z).1
  rw [Set.eq_univ_of_forall (s := ψ ⁻¹' A) fun z => h (hs z).2, Set.image_univ,
    Subtype.range_coe] at h1
  exact V.isOpen.measure_ne_zero volume ⟨y, y.2⟩ h1

/-- **Singular representations do not count**: an open set of representations with a smooth
parametrisation by nine coordinates is null, because all of its members are singular. -/
theorem isLebesgueNull_singularTriple :
    IsLocalParametrization 𝓘(ℝ, ℍ[ℝ]) SingularTriple.param ∧
      IsLebesgueNull 𝓘(ℝ, ℍ[ℝ]) (Set.range SingularTriple.param) := by
  refine ⟨SingularTriple.isLocalParametrization_param, fun n V ψ _ hs => ?_⟩
  have h : ψ ⁻¹' Set.range SingularTriple.param = ∅ := Set.eq_empty_of_forall_notMem fun y hy =>
    SingularTriple.not_isSmoothPoint (SingularTriple.range_param ▸ hy) (hs y)
  simp [h]

/-- **Dimension zero**: in the symmetric group of three letters, a Lie group of dimension zero, a
single representation of the integers is not null. -/
theorem isLebesgueNull_perm_iff :
    letI := PermThree.discreteTop
    letI := PermThree.pointCharts
    haveI := PermThree.lieGroup_point
    ∀ A : Set (Multiplicative ℤ →* PermThree.S₃),
      IsLebesgueNull 𝓘(ℝ, PermThree.E₀) A ↔ A = ∅ := by
  let _ := PermThree.discreteTop
  let _ := PermThree.pointCharts
  have := PermThree.lieGroup_point
  let _ := homTopology (Multiplicative ℤ) PermThree.S₃
  have hd : DiscreteTopology (Multiplicative ℤ →* PermThree.S₃) := PermThree.discreteTopology_reps
  have hsub : Subsingleton PermThree.E₀ := inferInstance
  have hp : ∀ φ : Multiplicative ℤ →* PermThree.S₃, IsLocalParametrization 𝓘(ℝ, PermThree.E₀)
      fun _ : (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) => φ := fun φ =>
    ⟨Topology.IsEmbedding.of_subsingleton _, isOpen_discrete _, fun γ => contMDiff_const,
      fun x v _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _⟩
  refine fun A => ⟨fun h => Set.eq_empty_of_forall_notMem fun φ hφ => ?_, fun h => ?_⟩
  · have h1 := h 0 ⊤ _ (hp φ) fun _ => ⟨0, ⊤, _, hp φ, ⟨0, trivial⟩, rfl, fun u _ =>
      ⟨0, fun γ => Subsingleton.elim (α := PermThree.E₀) _ _⟩⟩
    rw [Set.preimage_const_of_mem hφ, Set.image_univ, Subtype.range_coe] at h1
    exact isOpen_univ.measure_ne_zero volume Set.univ_nonempty h1
  · intro n V ψ _ _
    simp [h]

end Null

end FurtherTheorems.PickrellXia.Sanity

end
