/-
The ends of cylinders, of mapping cylinders and of disjoint unions of bordisms in cohomology.
-/
import Canon.Bordism.Ends
import Canon.Bordism.Cylinder
import Canon.Bordism.Relabel
import Canon.Bordism.DisjointUnion
import Canon.Bordism.Lagrangian
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.SingularCohomology.Chains
import Mathlib.Topology.Algebra.Algebra

/-!
# Restriction of cohomology classes to the ends of a bordism

Cohomology classes of a bordism `W` from `M` to `N` are restricted to the two ends along
`BordismB.inEnd W` and `BordismB.outEnd W`.  A submodule `L` of the cohomology of `M` is carried
through `W` to the submodule `(L.comap i^*).map o^*` of the cohomology of `N`, the restrictions
to `N` of the classes of `W` whose restriction to `M` lies in `L`; here `i^*` and `o^*` are the
restrictions to the two ends.  This file computes these maps and submodules for cylinders,
mapping cylinders and disjoint unions.

The two ends of the cylinder `[0, 1] × M` are homotopic sections of the projection onto `M`,
which is a homotopy equivalence.  Hence they induce the same isomorphism on cohomology, and a
submodule carried through the cylinder, in either direction, is the submodule itself.  Through a
mapping cylinder a submodule is transported by the diffeomorphism, and through a disjoint union
of two bordisms a direct sum of two submodules is carried piece by piece, the cohomology of a
disjoint union being the product of the cohomologies of the pieces.

## Main results

* `BordismB.inEnd_cylinder_apply`, `BordismB.outEnd_cylinder_apply`: the two ends of the cylinder
  are `x ↦ (0, x)` and `x ↦ (1, x)`.
* `BordismB.homotopic_inEnd_outEnd_cylinder`: the two ends of the cylinder are homotopic.
* `BordismB.map_inEnd_cylinder_eq_map_outEnd`, `BordismB.bijective_map_inEnd_cylinder`: they induce
  the same map on cohomology, and it is bijective.
* `BordismB.map_comap_map_inEnd_cylinder`, `BordismB.map_comap_map_outEnd_cylinder`: a submodule
  carried through the cylinder is the submodule itself.
* `BordismB.inEnd_relabelIn`, `BordismB.outEnd_relabelIn`, `BordismB.map_inEnd_relabelIn`: the ends
  of a bordism whose incoming end is read through a diffeomorphism.
* `BordismB.map_comap_map_inEnd_relabelIn_cylinder`,
  `BordismB.map_comap_map_outEnd_relabelIn_cylinder`: through the mapping cylinder of a
  diffeomorphism `f` a submodule is carried to its preimage, and carried back to its image, under
  the pull-back of cohomology classes along `f`.
* `AlgebraicTopology.singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero`,
  `AlgebraicTopology.singularCohomologyB.exists_map_inl_eq_and_map_inr_eq`: a cohomology class of a
  disjoint union is determined by its restrictions to the two summands, and these are arbitrary.
* `BordismB.mem_sumLagrangian_iff`: membership in a direct sum of two subspaces.
* `BordismB.map_comap_map_inEnd_sum`, `BordismB.map_comap_map_outEnd_sum`: a direct sum of two
  subspaces carried through a disjoint union of two bordisms is the direct sum of the carried
  subspaces.
-/

open scoped Manifold ContDiff
open AlgebraicTopology Set

universe u v w

noncomputable section

namespace AlgebraicTopology

/-- A cohomology class of a disjoint union whose restrictions to the two summands vanish is
zero. -/
theorem singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (R : Type w) [CommRing R]
    (A : Type v) [AddCommGroup A] [Module R A] (n : ℕ) (a : singularCohomologyB R (X ⊕ Y) A n)
    (h1 : singularCohomologyB.map R A n (ContinuousMap.sumInl : C(X, X ⊕ Y)) a = 0)
    (h2 : singularCohomologyB.map R A n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) a = 0) : a = 0 := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  rw [singularCohomologyB.map_mk, singularCohomologyB.mk_eq_zero_iff, coe_singularCocycleMap]
    at h1 h2
  rw [singularCohomologyB.mk_eq_zero_iff]
  cases n with
  | zero =>
    rw [mem_singularCoboundaries_zero_iff] at h1 h2 ⊢
    funext σ
    rcases exists_singularSimplexMap_inl_or_inr 0 σ with ⟨σ', rfl⟩ | ⟨σ', rfl⟩
    · exact congrFun h1 σ'
    · exact congrFun h2 σ'
  | succ m =>
    rw [mem_singularCoboundaries_succ_iff] at h1 h2 ⊢
    obtain ⟨ψ₁, hψ₁⟩ := h1
    obtain ⟨ψ₂, hψ₂⟩ := h2
    refine ⟨Function.extend (singularSimplexMap m (ContinuousMap.sumInl : C(X, X ⊕ Y))) ψ₁ 0 +
      Function.extend (singularSimplexMap m (ContinuousMap.sumInr : C(Y, X ⊕ Y))) ψ₂ 0, ?_⟩
    rw [map_add, singularCoboundary_extend_inl, singularCoboundary_extend_inr, hψ₁, hψ₂]
    funext σ
    rcases exists_singularSimplexMap_inl_or_inr (m + 1) σ with ⟨σ', rfl⟩ | ⟨σ', rfl⟩
    · rw [Pi.add_apply, (singularSimplexMap_injective (m + 1) Sum.inl_injective).extend_apply,
        Function.extend_apply' _ _ _ (by
          rintro ⟨τ, hτ⟩
          exact singularSimplexMap_inl_ne_inr (m + 1) σ' τ hτ.symm)]
      simp [singularCochainMap_apply]
    · rw [Pi.add_apply, (singularSimplexMap_injective (m + 1) Sum.inr_injective).extend_apply,
        Function.extend_apply' _ _ _ (by
          rintro ⟨τ, hτ⟩
          exact singularSimplexMap_inl_ne_inr (m + 1) τ σ' hτ)]
      simp [singularCochainMap_apply]

/-- Two cohomology classes of the two summands of a disjoint union are the restrictions of one
class of the union. -/
theorem singularCohomologyB.exists_map_inl_eq_and_map_inr_eq
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (R : Type w) [CommRing R]
    (A : Type v) [AddCommGroup A] [Module R A] (n : ℕ) (b₁ : singularCohomologyB R X A n)
    (b₂ : singularCohomologyB R Y A n) :
    ∃ c : singularCohomologyB R (X ⊕ Y) A n,
      singularCohomologyB.map R A n (ContinuousMap.sumInl : C(X, X ⊕ Y)) c = b₁ ∧
        singularCohomologyB.map R A n (ContinuousMap.sumInr : C(Y, X ⊕ Y)) c = b₂ := by
  obtain ⟨c₁, hc₁, hc₁'⟩ :=
    singularCohomologyB.exists_map_inl_eq_and_map_inr_eq_zero (Y := Y) R A n b₁
  obtain ⟨c₂, hc₂, hc₂'⟩ :=
    singularCohomologyB.exists_map_inr_eq_and_map_inl_eq_zero (X := X) R A n b₂
  exact ⟨c₁ + c₂, by rw [map_add, hc₁, hc₂', add_zero], by rw [map_add, hc₁', hc₂, zero_add]⟩

end AlgebraicTopology

/-- Carrying a direct sum of two submodules through a direct sum of two correspondences.  Let
`H`, `A`, `B` be modules with pairs of maps `p₁, p₂`, `a₁, a₂`, `q₁, q₂` to modules `H₁, H₂`,
`A₁, A₂`, `B₁, B₂`, the pair `p₁, p₂` being jointly surjective and the pair `q₁, q₂` jointly
injective, and let `i : H → A`, `o : H → B` be compatible with maps `i₁, i₂`, `o₁, o₂` between
the pieces.  Then the image under `o` of the elements whose image under `i` has components in
`L` and `L'` consists of the elements whose components are images under `o₁` and `o₂` of
elements sent into `L` by `i₁` and into `L'` by `i₂`. -/
theorem Submodule.map_comap_comap_inf_comap_eq {R : Type*} [Ring R]
    {H H₁ H₂ A A₁ A₂ B B₁ B₂ : Type*}
    [AddCommGroup H] [Module R H] [AddCommGroup H₁] [Module R H₁] [AddCommGroup H₂] [Module R H₂]
    [AddCommGroup A] [Module R A] [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
    [AddCommGroup B] [Module R B] [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]
    (p₁ : H →ₗ[R] H₁) (p₂ : H →ₗ[R] H₂) (a₁ : A →ₗ[R] A₁) (a₂ : A →ₗ[R] A₂)
    (q₁ : B →ₗ[R] B₁) (q₂ : B →ₗ[R] B₂) (i : H →ₗ[R] A) (o : H →ₗ[R] B)
    (i₁ : H₁ →ₗ[R] A₁) (i₂ : H₂ →ₗ[R] A₂) (o₁ : H₁ →ₗ[R] B₁) (o₂ : H₂ →ₗ[R] B₂)
    (hp : ∀ b₁ b₂, ∃ c, p₁ c = b₁ ∧ p₂ c = b₂) (hq : ∀ d, q₁ d = 0 → q₂ d = 0 → d = 0)
    (hi₁ : ∀ b, a₁ (i b) = i₁ (p₁ b)) (hi₂ : ∀ b, a₂ (i b) = i₂ (p₂ b))
    (ho₁ : ∀ b, q₁ (o b) = o₁ (p₁ b)) (ho₂ : ∀ b, q₂ (o b) = o₂ (p₂ b))
    (L : Submodule R A₁) (L' : Submodule R A₂) :
    ((L.comap a₁ ⊓ L'.comap a₂).comap i).map o =
      ((L.comap i₁).map o₁).comap q₁ ⊓ ((L'.comap i₂).map o₂).comap q₂ := by
  ext d
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.mem_inf]
  constructor
  · rintro ⟨b, ⟨hb1, hb2⟩, rfl⟩
    exact ⟨⟨p₁ b, by rw [← hi₁]; exact hb1, (ho₁ b).symm⟩,
      ⟨p₂ b, by rw [← hi₂]; exact hb2, (ho₂ b).symm⟩⟩
  · rintro ⟨⟨b₁, hb₁, h1⟩, ⟨b₂, hb₂, h2⟩⟩
    obtain ⟨c, hc1, hc2⟩ := hp b₁ b₂
    refine ⟨c, ⟨by rw [hi₁, hc1]; exact hb₁, by rw [hi₂, hc2]; exact hb₂⟩, ?_⟩
    exact sub_eq_zero.1 (hq _ (by rw [map_sub, ho₁, hc1, h1, sub_self])
      (by rw [map_sub, ho₂, hc2, h2, sub_self]))

namespace BordismB

variable {m : ℕ} (M : ClosedOrientedManifold m)

/-! ### The cylinder -/

/-- The incoming end of the cylinder over `M` is `x ↦ (0, x)`. -/
theorem inEnd_cylinder_apply (x : M.carrier) :
    (cylinder M).inEnd x = ((⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1), x) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change ((cylinderInCollar M.carrier (Manifold.halfLineMk 0, x)).1 : ℝ) = 0
  rw [cylinderInCollar_fst]
  simp [collarProfile_zero]

/-- The outgoing end of the cylinder over `M` is `x ↦ (1, x)`. -/
theorem outEnd_cylinder_apply (x : M.carrier) :
    (cylinder M).outEnd x = ((⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1), x) := by
  refine Prod.ext (Subtype.ext ?_) rfl
  change ((cylinderOutCollar M.carrier (Manifold.halfLineMk 0, x)).1 : ℝ) = 1
  rw [cylinderOutCollar_fst]
  simp [collarProfile_zero]

/-- The projection of the cylinder `[0, 1] × M` onto `M`. -/
def cylinderProj : C((cylinder M).carrier, M.carrier) :=
  ⟨fun p : Icc (0 : ℝ) 1 × M.carrier => p.2, continuous_snd⟩

/-- The incoming end of the cylinder is a section of the projection onto `M`. -/
theorem cylinderProj_comp_inEnd : (cylinderProj M).comp (cylinder M).inEnd = ContinuousMap.id _ :=
  ContinuousMap.ext fun x => congrArg Prod.snd (inEnd_cylinder_apply M x)

/-- The outgoing end of the cylinder is a section of the projection onto `M`. -/
theorem cylinderProj_comp_outEnd :
    (cylinderProj M).comp (cylinder M).outEnd = ContinuousMap.id _ :=
  ContinuousMap.ext fun x => congrArg Prod.snd (outEnd_cylinder_apply M x)

/-- The two ends of the cylinder over `M` are homotopic: `(s, x) ↦ (s, x)` is a homotopy from the
incoming end to the outgoing end. -/
theorem homotopic_inEnd_outEnd_cylinder : (cylinder M).inEnd.Homotopic (cylinder M).outEnd :=
  ⟨{ toFun := fun p : unitInterval × M.carrier => ((p.1, p.2) : Icc (0 : ℝ) 1 × M.carrier)
     continuous_toFun := continuous_id
     map_zero_left := fun x => (inEnd_cylinder_apply M x).symm
     map_one_left := fun x => (outEnd_cylinder_apply M x).symm }⟩

/-- The cylinder retracts by deformation onto its incoming end: `(s, (t, x)) ↦ (s t, x)` is a
homotopy from the projection followed by the incoming end to the identity. -/
theorem homotopic_inEnd_comp_cylinderProj :
    ((cylinder M).inEnd.comp (cylinderProj M)).Homotopic (ContinuousMap.id _) :=
  ⟨{ toFun := fun p : unitInterval × (Icc (0 : ℝ) 1 × M.carrier) =>
       ((p.1 * p.2.1, p.2.2) : Icc (0 : ℝ) 1 × M.carrier)
     continuous_toFun :=
       (continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
         (continuous_snd.comp continuous_snd)
     map_zero_left := fun p => by
       have h : ((cylinder M).inEnd.comp (cylinderProj M)) p = (cylinder M).inEnd p.2 := rfl
       rw [h, inEnd_cylinder_apply]
       exact Prod.ext (Subtype.ext (by simp)) rfl
     map_one_left := fun p => Prod.ext (Subtype.ext (by simp)) rfl }⟩

section Coefficients

variable (R : Type w) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A] (n : ℕ)

/-- The two ends of the cylinder induce the same map on cohomology. -/
theorem map_inEnd_cylinder_eq_map_outEnd :
    singularCohomologyB.map R A n (cylinder M).inEnd =
      singularCohomologyB.map R A n (cylinder M).outEnd :=
  singularCohomologyB.map_eq_of_homotopic R A n (homotopic_inEnd_outEnd_cylinder M)

/-- Every cohomology class of `M` is the restriction of a class of the cylinder over `M`. -/
theorem surjective_map_inEnd_cylinder :
    Function.Surjective (singularCohomologyB.map R A n (cylinder M).inEnd) := by
  intro a
  refine ⟨singularCohomologyB.map R A n (cylinderProj M) a, ?_⟩
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp, cylinderProj_comp_inEnd,
    singularCohomologyB.map_id, LinearMap.id_apply]

/-- A cohomology class of the cylinder over `M` is determined by its restriction to the incoming
end. -/
theorem injective_map_inEnd_cylinder :
    Function.Injective (singularCohomologyB.map R A n (cylinder M).inEnd) := by
  intro a b hab
  have h := congrArg (singularCohomologyB.map R A n (cylinderProj M)) hab
  rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
    singularCohomologyB.map_eq_of_homotopic R A n (homotopic_inEnd_comp_cylinderProj M),
    singularCohomologyB.map_id, LinearMap.id_apply, LinearMap.id_apply] at h

/-- Restriction to the incoming end is an isomorphism from the cohomology of the cylinder over
`M` onto the cohomology of `M`. -/
theorem bijective_map_inEnd_cylinder :
    Function.Bijective (singularCohomologyB.map R A n (cylinder M).inEnd) :=
  ⟨injective_map_inEnd_cylinder M R A n, surjective_map_inEnd_cylinder M R A n⟩

/-- Restriction to the outgoing end is an isomorphism from the cohomology of the cylinder over
`M` onto the cohomology of `M`. -/
theorem bijective_map_outEnd_cylinder :
    Function.Bijective (singularCohomologyB.map R A n (cylinder M).outEnd) :=
  map_inEnd_cylinder_eq_map_outEnd M R A n ▸ bijective_map_inEnd_cylinder M R A n

variable {R A n}

/-- A submodule of the cohomology of `M` carried through the cylinder over `M`, from the incoming
to the outgoing end, is the submodule itself. -/
theorem map_comap_map_inEnd_cylinder (L : Submodule R (singularCohomologyB R M.carrier A n)) :
    (L.comap (singularCohomologyB.map R A n (cylinder M).inEnd)).map
      (singularCohomologyB.map R A n (cylinder M).outEnd) = L := by
  rw [← map_inEnd_cylinder_eq_map_outEnd]
  exact Submodule.map_comap_eq_of_surjective (surjective_map_inEnd_cylinder M R A n) L

/-- A submodule of the cohomology of `M` carried back through the cylinder over `M`, from the
outgoing to the incoming end, is the submodule itself. -/
theorem map_comap_map_outEnd_cylinder (L : Submodule R (singularCohomologyB R M.carrier A n)) :
    (L.comap (singularCohomologyB.map R A n (cylinder M).outEnd)).map
      (singularCohomologyB.map R A n (cylinder M).inEnd) = L := by
  rw [← map_inEnd_cylinder_eq_map_outEnd]
  exact Submodule.map_comap_eq_of_surjective (surjective_map_inEnd_cylinder M R A n) L

end Coefficients

/-! ### Relabelling of the incoming end -/

variable {M} {M' N : ClosedOrientedManifold m}

/-- The incoming end of a bordism read through a diffeomorphism `f` is the incoming end composed
with `f`. -/
theorem inEnd_relabelIn (W : BordismB M N) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hf : M'.orientation.Preserves M.orientation f) :
    (W.relabelIn f hf).inEnd = W.inEnd.comp ⟨f, f.continuous⟩ :=
  rfl

/-- Reading the incoming end of a bordism through a diffeomorphism does not change the outgoing
end. -/
theorem outEnd_relabelIn (W : BordismB M N) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hf : M'.orientation.Preserves M.orientation f) : (W.relabelIn f hf).outEnd = W.outEnd :=
  rfl

section Coefficients

variable {R : Type w} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A] {n : ℕ}

/-- Restricting a class to the incoming end read through a diffeomorphism `f` is restricting it
to the incoming end and pulling it back along `f`. -/
theorem map_inEnd_relabelIn (W : BordismB M N) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hf : M'.orientation.Preserves M.orientation f) (c : singularCohomologyB R W.carrier A n) :
    singularCohomologyB.map R A n (W.relabelIn f hf).inEnd c =
      singularCohomologyB.map R A n ⟨f, f.continuous⟩ (singularCohomologyB.map R A n W.inEnd c) :=
  LinearMap.congr_fun (singularCohomologyB.map_comp R A n W.inEnd ⟨f, f.continuous⟩) c

/-- Carrying a submodule `L` through a bordism whose incoming end is read through a
diffeomorphism `f`: first take the classes whose pull-back along `f` lies in `L`, then carry them
through the bordism. -/
theorem map_comap_map_inEnd_relabelIn (W : BordismB M N)
    (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hf : M'.orientation.Preserves M.orientation f)
    (L : Submodule R (singularCohomologyB R M'.carrier A n)) :
    (L.comap (singularCohomologyB.map R A n (W.relabelIn f hf).inEnd)).map
        (singularCohomologyB.map R A n (W.relabelIn f hf).outEnd) =
      ((L.comap (singularCohomologyB.map R A n ⟨f, f.continuous⟩)).comap
        (singularCohomologyB.map R A n W.inEnd)).map (singularCohomologyB.map R A n W.outEnd) := by
  change (L.comap (singularCohomologyB.map R A n (W.inEnd.comp ⟨f, f.continuous⟩))).map
    (singularCohomologyB.map R A n W.outEnd) = _
  rw [singularCohomologyB.map_comp, Submodule.comap_comp]

/-- Carrying a submodule `L` back through a bordism whose incoming end is read through a
diffeomorphism `f`: first carry it back through the bordism, then pull the classes back along
`f`. -/
theorem map_comap_map_outEnd_relabelIn (W : BordismB M N)
    (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hf : M'.orientation.Preserves M.orientation f)
    (L : Submodule R (singularCohomologyB R N.carrier A n)) :
    (L.comap (singularCohomologyB.map R A n (W.relabelIn f hf).outEnd)).map
        (singularCohomologyB.map R A n (W.relabelIn f hf).inEnd) =
      ((L.comap (singularCohomologyB.map R A n W.outEnd)).map
        (singularCohomologyB.map R A n W.inEnd)).map
          (singularCohomologyB.map R A n ⟨f, f.continuous⟩) := by
  change (L.comap (singularCohomologyB.map R A n W.outEnd)).map
    (singularCohomologyB.map R A n (W.inEnd.comp ⟨f, f.continuous⟩)) = _
  rw [singularCohomologyB.map_comp, Submodule.map_comp]

/-- Through the mapping cylinder of a diffeomorphism `f : M' ≃ M`, the cylinder over `M` with its
incoming end read through `f`, a submodule `L` of the cohomology of `M'` is carried to the
classes of `M` whose pull-back along `f` lies in `L`. -/
theorem map_comap_map_inEnd_relabelIn_cylinder (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hf : M'.orientation.Preserves M.orientation f)
    (L : Submodule R (singularCohomologyB R M'.carrier A n)) :
    (L.comap (singularCohomologyB.map R A n ((cylinder M).relabelIn f hf).inEnd)).map
        (singularCohomologyB.map R A n ((cylinder M).relabelIn f hf).outEnd) =
      L.comap (singularCohomologyB.map R A n ⟨f, f.continuous⟩) := by
  rw [map_comap_map_inEnd_relabelIn, map_comap_map_inEnd_cylinder]

/-- Through the mapping cylinder of a diffeomorphism `f : M' ≃ M`, the cylinder over `M` with its
incoming end read through `f`, a submodule `L` of the cohomology of `M` is carried back to the
pull-backs along `f` of the classes of `L`. -/
theorem map_comap_map_outEnd_relabelIn_cylinder (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hf : M'.orientation.Preserves M.orientation f)
    (L : Submodule R (singularCohomologyB R M.carrier A n)) :
    (L.comap (singularCohomologyB.map R A n ((cylinder M).relabelIn f hf).outEnd)).map
        (singularCohomologyB.map R A n ((cylinder M).relabelIn f hf).inEnd) =
      L.map (singularCohomologyB.map R A n ⟨f, f.continuous⟩) := by
  rw [map_comap_map_outEnd_relabelIn, map_comap_map_outEnd_cylinder]

end Coefficients

/-! ### Disjoint unions -/

variable {N' : ClosedOrientedManifold m}

/-- A class of a disjoint union lies in the direct sum of two subspaces exactly when its
restrictions to the two pieces lie in the two subspaces. -/
theorem mem_sumLagrangian_iff {L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1)}
    {L' : Submodule ℝ (singularCohomologyB ℝ M'.carrier ℝ 1)}
    {a : singularCohomologyB ℝ (M.sum M').carrier ℝ 1} :
    a ∈ sumLagrangian L L' ↔
      singularCohomologyB.map ℝ ℝ 1
          (ContinuousMap.sumInl : C(M.carrier, (M.sum M').carrier)) a ∈ L ∧
        singularCohomologyB.map ℝ ℝ 1
          (ContinuousMap.sumInr : C(M'.carrier, (M.sum M').carrier)) a ∈ L' :=
  Iff.rfl

/-- Restricting a class of a disjoint union of two bordisms to its incoming end and then to the
first piece is restricting it to the first bordism and then to its incoming end. -/
theorem map_sumInl_map_inEnd_sum (W : BordismB M N) (W' : BordismB M' N')
    (b : singularCohomologyB ℝ (W.sum W').carrier ℝ 1) :
    singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInl : C(M.carrier, (M.sum M').carrier))
        (singularCohomologyB.map ℝ ℝ 1 (W.sum W').inEnd b) =
      singularCohomologyB.map ℝ ℝ 1 W.inEnd (singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInl : C(W.carrier, (W.sum W').carrier)) b) :=
  LinearMap.congr_fun ((singularCohomologyB.map_comp ℝ ℝ 1 (W.sum W').inEnd
    (ContinuousMap.sumInl : C(M.carrier, (M.sum M').carrier))).symm.trans
      (singularCohomologyB.map_comp ℝ ℝ 1
        (ContinuousMap.sumInl : C(W.carrier, (W.sum W').carrier)) W.inEnd)) b

/-- Restricting a class of a disjoint union of two bordisms to its incoming end and then to the
second piece is restricting it to the second bordism and then to its incoming end. -/
theorem map_sumInr_map_inEnd_sum (W : BordismB M N) (W' : BordismB M' N')
    (b : singularCohomologyB ℝ (W.sum W').carrier ℝ 1) :
    singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInr : C(M'.carrier, (M.sum M').carrier))
        (singularCohomologyB.map ℝ ℝ 1 (W.sum W').inEnd b) =
      singularCohomologyB.map ℝ ℝ 1 W'.inEnd (singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInr : C(W'.carrier, (W.sum W').carrier)) b) :=
  LinearMap.congr_fun ((singularCohomologyB.map_comp ℝ ℝ 1 (W.sum W').inEnd
    (ContinuousMap.sumInr : C(M'.carrier, (M.sum M').carrier))).symm.trans
      (singularCohomologyB.map_comp ℝ ℝ 1
        (ContinuousMap.sumInr : C(W'.carrier, (W.sum W').carrier)) W'.inEnd)) b

/-- Restricting a class of a disjoint union of two bordisms to its outgoing end and then to the
first piece is restricting it to the first bordism and then to its outgoing end. -/
theorem map_sumInl_map_outEnd_sum (W : BordismB M N) (W' : BordismB M' N')
    (b : singularCohomologyB ℝ (W.sum W').carrier ℝ 1) :
    singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInl : C(N.carrier, (N.sum N').carrier))
        (singularCohomologyB.map ℝ ℝ 1 (W.sum W').outEnd b) =
      singularCohomologyB.map ℝ ℝ 1 W.outEnd (singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInl : C(W.carrier, (W.sum W').carrier)) b) :=
  LinearMap.congr_fun ((singularCohomologyB.map_comp ℝ ℝ 1 (W.sum W').outEnd
    (ContinuousMap.sumInl : C(N.carrier, (N.sum N').carrier))).symm.trans
      (singularCohomologyB.map_comp ℝ ℝ 1
        (ContinuousMap.sumInl : C(W.carrier, (W.sum W').carrier)) W.outEnd)) b

/-- Restricting a class of a disjoint union of two bordisms to its outgoing end and then to the
second piece is restricting it to the second bordism and then to its outgoing end. -/
theorem map_sumInr_map_outEnd_sum (W : BordismB M N) (W' : BordismB M' N')
    (b : singularCohomologyB ℝ (W.sum W').carrier ℝ 1) :
    singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInr : C(N'.carrier, (N.sum N').carrier))
        (singularCohomologyB.map ℝ ℝ 1 (W.sum W').outEnd b) =
      singularCohomologyB.map ℝ ℝ 1 W'.outEnd (singularCohomologyB.map ℝ ℝ 1
        (ContinuousMap.sumInr : C(W'.carrier, (W.sum W').carrier)) b) :=
  LinearMap.congr_fun ((singularCohomologyB.map_comp ℝ ℝ 1 (W.sum W').outEnd
    (ContinuousMap.sumInr : C(N'.carrier, (N.sum N').carrier))).symm.trans
      (singularCohomologyB.map_comp ℝ ℝ 1
        (ContinuousMap.sumInr : C(W'.carrier, (W.sum W').carrier)) W'.outEnd)) b

/-- Carrying a direct sum of two subspaces through a disjoint union of two bordisms, from the
incoming to the outgoing end, gives the direct sum of the two subspaces carried through the two
bordisms. -/
theorem map_comap_map_inEnd_sum (W : BordismB M N) (W' : BordismB M' N')
    (L : Submodule ℝ (singularCohomologyB ℝ M.carrier ℝ 1))
    (L' : Submodule ℝ (singularCohomologyB ℝ M'.carrier ℝ 1)) :
    ((sumLagrangian L L').comap (singularCohomologyB.map ℝ ℝ 1 (W.sum W').inEnd)).map
        (singularCohomologyB.map ℝ ℝ 1 (W.sum W').outEnd) =
      sumLagrangian
        ((L.comap (singularCohomologyB.map ℝ ℝ 1 W.inEnd)).map
          (singularCohomologyB.map ℝ ℝ 1 W.outEnd))
        ((L'.comap (singularCohomologyB.map ℝ ℝ 1 W'.inEnd)).map
          (singularCohomologyB.map ℝ ℝ 1 W'.outEnd)) :=
  Submodule.map_comap_comap_inf_comap_eq
    (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInl : C(W.carrier, (W.sum W').carrier)))
    (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInr : C(W'.carrier, (W.sum W').carrier)))
    (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInl : C(M.carrier, (M.sum M').carrier)))
    (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInr : C(M'.carrier, (M.sum M').carrier)))
    (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInl : C(N.carrier, (N.sum N').carrier)))
    (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInr : C(N'.carrier, (N.sum N').carrier)))
    (singularCohomologyB.map ℝ ℝ 1 (W.sum W').inEnd)
    (singularCohomologyB.map ℝ ℝ 1 (W.sum W').outEnd)
    (singularCohomologyB.map ℝ ℝ 1 W.inEnd) (singularCohomologyB.map ℝ ℝ 1 W'.inEnd)
    (singularCohomologyB.map ℝ ℝ 1 W.outEnd) (singularCohomologyB.map ℝ ℝ 1 W'.outEnd)
    (singularCohomologyB.exists_map_inl_eq_and_map_inr_eq (X := W.carrier) (Y := W'.carrier)
      ℝ ℝ 1)
    (singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero (X := N.carrier)
      (Y := N'.carrier) ℝ ℝ 1)
    (map_sumInl_map_inEnd_sum W W') (map_sumInr_map_inEnd_sum W W')
    (map_sumInl_map_outEnd_sum W W') (map_sumInr_map_outEnd_sum W W') L L'

/-- Carrying a direct sum of two subspaces back through a disjoint union of two bordisms, from
the outgoing to the incoming end, gives the direct sum of the two subspaces carried back through
the two bordisms. -/
theorem map_comap_map_outEnd_sum (W : BordismB M N) (W' : BordismB M' N')
    (L : Submodule ℝ (singularCohomologyB ℝ N.carrier ℝ 1))
    (L' : Submodule ℝ (singularCohomologyB ℝ N'.carrier ℝ 1)) :
    ((sumLagrangian L L').comap (singularCohomologyB.map ℝ ℝ 1 (W.sum W').outEnd)).map
        (singularCohomologyB.map ℝ ℝ 1 (W.sum W').inEnd) =
      sumLagrangian
        ((L.comap (singularCohomologyB.map ℝ ℝ 1 W.outEnd)).map
          (singularCohomologyB.map ℝ ℝ 1 W.inEnd))
        ((L'.comap (singularCohomologyB.map ℝ ℝ 1 W'.outEnd)).map
          (singularCohomologyB.map ℝ ℝ 1 W'.inEnd)) :=
  Submodule.map_comap_comap_inf_comap_eq
    (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInl : C(W.carrier, (W.sum W').carrier)))
    (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInr : C(W'.carrier, (W.sum W').carrier)))
    (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInl : C(N.carrier, (N.sum N').carrier)))
    (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInr : C(N'.carrier, (N.sum N').carrier)))
    (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInl : C(M.carrier, (M.sum M').carrier)))
    (singularCohomologyB.map ℝ ℝ 1 (ContinuousMap.sumInr : C(M'.carrier, (M.sum M').carrier)))
    (singularCohomologyB.map ℝ ℝ 1 (W.sum W').outEnd)
    (singularCohomologyB.map ℝ ℝ 1 (W.sum W').inEnd)
    (singularCohomologyB.map ℝ ℝ 1 W.outEnd) (singularCohomologyB.map ℝ ℝ 1 W'.outEnd)
    (singularCohomologyB.map ℝ ℝ 1 W.inEnd) (singularCohomologyB.map ℝ ℝ 1 W'.inEnd)
    (singularCohomologyB.exists_map_inl_eq_and_map_inr_eq (X := W.carrier) (Y := W'.carrier)
      ℝ ℝ 1)
    (singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero (X := M.carrier)
      (Y := M'.carrier) ℝ ℝ 1)
    (map_sumInl_map_outEnd_sum W W') (map_sumInr_map_outEnd_sum W W')
    (map_sumInl_map_inEnd_sum W W') (map_sumInr_map_inEnd_sum W W') L L'

end BordismB
