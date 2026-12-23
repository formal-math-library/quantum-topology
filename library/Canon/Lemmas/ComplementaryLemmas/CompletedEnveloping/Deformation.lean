import Canon.Lemmas.ComplementaryLemmas.CompletedEnveloping.Exact
import Canon.Lemmas.ComplementaryLemmas.CompletedEnveloping.Quotient
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.CompletedEnveloping
import Canon.RepresentationTheory.GeometricLanglands.Oper.Poisson

/-!
# Completed enveloping algebras as flat deformations

Let `L` be a filtered Lie algebra and `L'` its quotient by a central element `h`. If the subspaces
of the filtration are Lie subalgebras that do not meet the center, then `h` is no zero divisor in
the completed enveloping algebra of `L`, and the completed enveloping algebra of `L'` is the
quotient by `h`.

* `ComplementaryLemmas.completionDeformation`: the completion of a topological ring as a deformation.
* `ComplementaryLemmas.LieFiltration.deformation`: the statement for the completed enveloping algebras.
-/

noncomputable section

open Filter Topology UniformSpace UniversalEnvelopingAlgebra

namespace ComplementaryLemmas

section Ring

variable {A A' : Type*} [Ring A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [Ring A'] [UniformSpace A'] [IsUniformAddGroup A'] [IsTopologicalRing A'] {V : ℕ → AddSubgroup A}
  (hVa : Antitone V) (hV : (𝓝 (0 : A)).HasBasis (fun _ => True) fun n => (V n : Set A)) {h : A}

omit [IsUniformAddGroup A] in
include hV in
/-- The multiplication by `h` is inducing if `h` is no zero divisor modulo the subgroups `V n`. -/
theorem isInducing_mulLeft (hh : ∀ n a, h * a ∈ V n ↔ a ∈ V n) :
    IsInducing (AddMonoidHom.mulLeft h) := by
  rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero]
  refine hV.eq_of_same_basis ?_
  convert hV.comap (AddMonoidHom.mulLeft h) using 2 with n
  exact Set.ext fun a => (hh n a).symm

/-- The completion of the multiplication by `h` is the multiplication by `h`. -/
theorem completion_mulLeft (hc : Continuous (AddMonoidHom.mulLeft h)) (a : Completion A) :
    (AddMonoidHom.mulLeft h).completion hc a = h * a := by
  induction a using Completion.induction_on with
  | hp => exact isClosed_eq (AddMonoidHom.continuous_completion _ hc) (continuous_const_mul _)
  | ih a => rw [AddMonoidHom.completion_coe, AddMonoidHom.coe_mulLeft, Completion.coe_mul]

/-- The completion of a topological ring `A` with a central element `h` that is no zero divisor
modulo a countable basis of neighbourhoods of zero, as a deformation of the completion of the
quotient `A'` of `A` by `h`. -/
def completionDeformation (hc : ∀ a, Commute h a) (hh : ∀ n a, h * a ∈ V n ↔ a ∈ V n)
    {q : A →+* A'} (hq : Continuous q) (hqs : Function.Surjective q)
    (hqh : ∀ a, q a = 0 ↔ ∃ b, a = h * b)
    (hW : (𝓝 (0 : A')).HasBasis (fun _ => True) fun n => ((V n).map (q : A →+ A') : Set A')) :
    FlatDeformation (Completion A) (Completion A') where
  h := h
  h_mul_comm a := by
    induction a using Completion.induction_on with
    | hp => exact isClosed_eq (continuous_const_mul _) (continuous_mul_const _)
    | ih a => rw [← Completion.coe_mul, ← Completion.coe_mul, (hc a).eq]
  h_mul_eq_zero a ha := by
    have hi := isInducing_mulLeft hV hh
    rw [← completion_mulLeft hi.continuous] at ha
    exact completion_injective hi (ha.trans (map_zero _).symm)
  π := Completion.mapRingHom q hq
  π_surjective := completion_surjective hVa hV (p := (q : A →+ A')) hq hqs hW
  π_eq_zero_iff a := by
    have hi := isInducing_mulLeft hV hh
    refine (completion_exact hVa hV (p := (q : A →+ A')) hq hW hi
      (fun a => (hqh a).trans (exists_congr fun b => eq_comm)) a).trans ?_
    exact exists_congr fun b => by rw [completion_mulLeft, eq_comm]

end Ring

namespace LieFiltration

variable {k L L' : Type*} [Field k] [LieRing L] [LieAlgebra k L] [LieRing L'] [LieAlgebra k L']
  {F : LieFiltration k L} {F' : LieFiltration k L'} {z h : LieAlgebra.center k L}
  {z' : LieAlgebra.center k L'} {f : L →ₗ⁅k⁆ L'} (hz : f z = z')

/-- The map of the normalized enveloping algebras as a map of topological rings. -/
def topologicalMap (F : LieFiltration k L) (F' : LieFiltration k L') (hz : f z = z') :
    F.TopologicalEnveloping z →+* F'.TopologicalEnveloping z' :=
  (normalizedMap f hz : NormalizedEnvelopingAlgebra k z →+* NormalizedEnvelopingAlgebra k z')

/-- The left ideal `J n` as a subgroup of the topological ring. -/
def idealSubgroup (F : LieFiltration k L) (z : LieAlgebra.center k L) (n : ℕ) :
    AddSubgroup (F.TopologicalEnveloping z) :=
  (F.leftIdeal z n).toAddSubgroup

/-- The left ideals `J n` are a basis of the neighbourhoods of zero. -/
theorem hasBasis_idealSubgroup (F : LieFiltration k L) (z : LieAlgebra.center k L) :
    (𝓝 (0 : F.TopologicalEnveloping z)).HasBasis (fun _ => True)
      fun n => (F.idealSubgroup z n : Set (F.TopologicalEnveloping z)) :=
  (F.ringSubgroupsBasis z).hasBasis_nhds_zero

/-- The map of the normalized enveloping algebras takes the left ideals `J n` to the left ideals
`J n` if the map of the Lie algebras is surjective and takes the filtration to the filtration. -/
theorem map_idealSubgroup (hf : Function.Surjective f)
    (hF : ∀ n, (F.space n).map (f : L →ₗ[k] L') = F'.space n) (n : ℕ) :
    (F.idealSubgroup z n).map (topologicalMap F F' hz : _ →+ _) = F'.idealSubgroup z' n := by
  have h1 : (F.leftIdeal z n).map (normalizedMap f hz) = F'.leftIdeal z' n := by
    rw [leftIdeal, leftIdeal, Ideal.map_span, ← hF, Submodule.map_coe, Set.image_image,
      Set.image_image]
    exact congrArg _ (Set.image_congr fun x _ => normalizedMap_ι hz x)
  ext a
  change _ ↔ a ∈ F'.leftIdeal z' n
  rw [← h1]
  exact (Ideal.mem_map_iff_of_surjective _ (normalizedMap_surjective hz hf)).symm

/-- The map of the normalized enveloping algebras is continuous. -/
theorem continuous_topologicalMap (hf : Function.Surjective f)
    (hF : ∀ n, (F.space n).map (f : L →ₗ[k] L') = F'.space n) :
    Continuous (topologicalMap F F' hz) := by
  refine continuous_of_continuousAt_zero (topologicalMap F F' hz) ?_
  rw [ContinuousAt, map_zero]
  refine ((F.hasBasis_idealSubgroup z).tendsto_iff (F'.hasBasis_idealSubgroup z')).mpr fun n _ =>
    ⟨n, trivial, fun a ha => ?_⟩
  rw [← map_idealSubgroup hz hf hF]
  exact ⟨a, ha, rfl⟩

/-- Let `f : L → L'` be a surjective map of filtered Lie algebras whose kernel is spanned by a
central element `h`. If the subspaces of the filtration are Lie subalgebras that do not meet the
span of `h` and of the central element `z`, the completed enveloping algebra of `L` is a deformation
of that of `L'` with the parameter `h`. -/
def deformation [CharZero k] (hf : Function.Surjective f)
    (hh : ∀ x, f x = 0 ↔ ∃ c : k, x = c • (h : L))
    (hF : ∀ n, (F.space n).map (f : L →ₗ[k] L') = F'.space n)
    (hL : ∀ n, ∀ x ∈ F.space n, ∀ y ∈ F.space n, ⁅x, y⁆ ∈ F.space n)
    (hzh : LinearIndependent k ![(z : L), (h : L)])
    (hd : Disjoint (Submodule.span k {(z : L), (h : L)}) (F.space 0)) :
    FlatDeformation (F.CompletedEnveloping z) (F'.CompletedEnveloping z') :=
  completionDeformation (V := F.idealSubgroup z) (fun _ _ h => F.leftIdeal_antitone z h)
    (F.hasBasis_idealSubgroup z) (h := NormalizedEnvelopingAlgebra.mk k z (ι k (h : L)))
    (q := topologicalMap F F' hz) (commute_mk_ι_center h)
    (fun n a => ⟨mem_span_of_central_mul_mem hzh
      (H := { toSubmodule := F.space n, lie_mem' := fun hx hy => hL n _ hx _ hy })
      (hd.mono_right (F.antitone (Nat.zero_le n))), fun ha => Ideal.mul_mem_left _ _ ha⟩)
    (continuous_topologicalMap hz hf hF) (normalizedMap_surjective hz hf)
    (fun a => normalizedMap_eq_zero_iff hz hf hh)
    (by simp_rw [map_idealSubgroup hz hf hF]; exact F'.hasBasis_idealSubgroup z')

end LieFiltration

end ComplementaryLemmas
