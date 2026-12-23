import Canon.Algebra.Lie.ContinuousCochains
import Canon.Lemmas.ComplementaryLemmas.SemiInfinite.Continuous
import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# Structure maps of semi-infinite cohomology in any codimension

Let `𝔞 ⊆ 𝔟` be open subalgebras of a topological Lie algebra over a field, with a quotient of finite
dimension `d`, and `v` a volume form on the quotient that `𝔞` kills.  The product with `v` gives a
map from the shifted complex of continuous cochains of `𝔞` to that of `𝔟`, natural in the module.

## Main definitions

* `ComplementaryLemmas.SemiInfinite.structureMap`: that map.

## Main results

* `ComplementaryLemmas.SemiInfinite.differential_eq`: the differential of the complex of continuous
  cochains is the one of the Chevalley–Eilenberg complex.
* `ComplementaryLemmas.SemiInfinite.totalWedge_append`: the values of the structure map.
-/

universe u v w

noncomputable section

open CategoryTheory LieModule.Cohomology ComplementaryLemmas.ChevalleyEilenberg
  ComplementaryLemmas.ContinuousCochains

namespace ComplementaryLemmas.SemiInfinite

/-- The differential of the complex of continuous cochains is the one of the Chevalley–Eilenberg
complex. -/
theorem differential_eq {k : Type u} [CommRing k] {𝔤 : Type v} [LieRing 𝔤] [LieAlgebra k 𝔤]
    {M : Type w} [AddCommGroup M] [Module k M] [LieRingModule 𝔤 M] [LieModule k 𝔤 M] (n : ℕ) :
    differential k 𝔤 M n = alternatingDifferential k 𝔤 M n :=
  LinearMap.ext fun c => (alternatingDifferential_eq_diff n c).symm

variable {k : Type u} [Field k] {L : Type v} [LieRing L] [LieAlgebra k L] {𝔞 𝔟 : LieSubalgebra k L}
  (hle : 𝔞 ≤ 𝔟)

/-- The quotient of a subalgebra by a smaller one. -/
abbrev StepQuotient (𝔞 𝔟 : LieSubalgebra k L) : Type v :=
  𝔟.toSubmodule ⧸ 𝔞.toSubmodule.comap 𝔟.toSubmodule.subtype

/-- The projection to the quotient. -/
def stepProj (𝔞 𝔟 : LieSubalgebra k L) : 𝔟 →ₗ[k] StepQuotient 𝔞 𝔟 :=
  (𝔞.toSubmodule.comap 𝔟.toSubmodule.subtype).mkQ

/-- The smaller subalgebra is the kernel of the projection. -/
theorem exact_stepProj :
    Function.Exact (LieSubalgebra.inclusion hle : 𝔞 →ₗ[k] 𝔟) (stepProj 𝔞 𝔟) := by
  intro y
  refine (Submodule.Quotient.mk_eq_zero _).trans ⟨fun h => ⟨⟨y, h⟩, rfl⟩, ?_⟩
  rintro ⟨x, rfl⟩
  exact x.2

variable {d : ℕ} (v : StepQuotient 𝔞 𝔟 [⋀^Fin d]→ₗ[k] k) {M : Type w} [AddCommGroup M] [Module k M]

/-- The inclusion is injective. -/
theorem injective_inclusion :
    Function.Injective (LieSubalgebra.inclusion hle : 𝔞 →ₗ[k] 𝔟) :=
  LieSubalgebra.inclusion_injective hle

/-- The product with the volume form, on sequences of cochains. -/
def totalWedge : (∀ n : ℕ, 𝔞 [⋀^Fin n]→ₗ[k] M) →ₗ[k] ∀ n : ℕ, 𝔟 [⋀^Fin n]→ₗ[k] M :=
  LinearMap.pi fun n => if h : d ≤ n then
    (AlternatingMap.domDomCongrₗ k (finCongr (Nat.add_sub_of_le h))).toLinearMap ∘ₗ
      volumeWedge (stepProj 𝔞 𝔟) (injective_inclusion hle) v (n - d) ∘ₗ LinearMap.proj (n - d)
    else 0

/-- The product in degrees less than the codimension. -/
theorem totalWedge_of_lt (c : ∀ n : ℕ, 𝔞 [⋀^Fin n]→ₗ[k] M) {n : ℕ} (h : n < d) :
    totalWedge hle v c n = 0 := by
  show (if h : d ≤ n then _ else (0 : _ →ₗ[k] _)) c = 0
  rw [dif_neg h.not_ge, LinearMap.zero_apply]

/-- The product in the other degrees. -/
theorem totalWedge_add (c : ∀ n : ℕ, 𝔞 [⋀^Fin n]→ₗ[k] M) (p : ℕ) :
    totalWedge hle v c (d + p) =
      volumeWedge (stepProj 𝔞 𝔟) (injective_inclusion hle) v p (c p) := by
  show (if h : d ≤ d + p then _ else (0 : _ →ₗ[k] _)) c = _
  rw [dif_pos (Nat.le_add_right d p)]
  have h : ∀ (q : ℕ) (_ : q = p) (h : d + q = d + p), AlternatingMap.domDomCongr (finCongr h)
      (volumeWedge (stepProj 𝔞 𝔟) (injective_inclusion hle) v q (c q)) =
        volumeWedge (stepProj 𝔞 𝔟) (injective_inclusion hle) v p (c p) := by
    rintro q rfl _
    rfl
  exact h _ (Nat.add_sub_cancel_left d p) _

/-- **The values of the product** on the tuples whose last entries lie in the smaller algebra. -/
theorem totalWedge_append (c : ∀ n : ℕ, 𝔞 [⋀^Fin n]→ₗ[k] M) {p : ℕ} (b : Fin d → 𝔟)
    (a : Fin p → 𝔞) : totalWedge hle v c (d + p)
      (Fin.append b fun i => LieSubalgebra.inclusion hle (a i)) =
        v (fun i => stepProj 𝔞 𝔟 (b i)) • c p a := by
  rw [totalWedge_add]
  exact volumeWedge_append (injective_inclusion hle) (exact_stepProj hle) v (c p) b a

section

variable [TopologicalSpace L] [IsTopologicalAddGroup L] (h𝔞 : IsOpen (𝔞 : Set L))

omit [IsTopologicalAddGroup L] in
include h𝔞 in
/-- The inclusion is an open embedding. -/
theorem isOpenEmbedding_inclusion :
    Topology.IsOpenEmbedding (LieSubalgebra.inclusion hle : 𝔞 →ₗ[k] 𝔟) :=
  ⟨Topology.IsEmbedding.inclusion hle, by
    rw [show Set.range (LieSubalgebra.inclusion hle : 𝔞 →ₗ[k] 𝔟) = Subtype.val ⁻¹' (𝔞 : Set L) from
      Set.ext fun y => ⟨by rintro ⟨x, rfl⟩; exact x.2, fun h => ⟨⟨y, h⟩, rfl⟩⟩]
    exact h𝔞.preimage continuous_subtype_val⟩

include h𝔞 in
/-- The product raises the degree by the codimension and keeps continuous cochains. -/
theorem totalWedge_mem {i : ℤ} {c : ∀ n : ℕ, 𝔞 [⋀^Fin n]→ₗ[k] M} (hc : c ∈ ofDegree k 𝔞 M i) :
    totalWedge hle v c ∈ ofDegree k 𝔟 M (i + d) := by
  intro n
  rcases lt_or_ge n d with h | h
  · rw [totalWedge_of_lt hle v c h]
    exact ⟨zero_mem _, fun _ => rfl⟩
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [totalWedge_add]
    refine ⟨volumeWedge_mem (isOpenEmbedding_inclusion hle h𝔞) (exact_stepProj hle) v (hc p).1,
      fun h => ?_⟩
    rw [(hc p).2 (by push_cast at h; omega), _root_.map_zero]

end

variable [LieRingModule L M] [LieModule k L M]
  (hv : ∀ (x : 𝔞) (b : Fin d → 𝔟), ∑ i, v (stepProj 𝔞 𝔟 ∘ Function.update b i
    ⁅LieSubalgebra.inclusion hle x, b i⁆) = 0)

include hv in
/-- The product commutes with the differentials up to a sign. -/
theorem totalDifferential_totalWedge [FiniteDimensional k (StepQuotient 𝔞 𝔟)]
    (hd : Module.finrank k (StepQuotient 𝔞 𝔟) = d) (c : ∀ n : ℕ, 𝔞 [⋀^Fin n]→ₗ[k] M) :
    totalDifferential k 𝔟 M (totalWedge hle v c) =
      (-1 : ℤ) ^ d • totalWedge hle v (totalDifferential k 𝔞 M c) := by
  have h0 : ∀ n ≤ d, totalWedge hle v (totalDifferential k 𝔞 M c) n = 0 := fun n hn => by
    rcases hn.lt_or_eq with h | rfl
    · exact totalWedge_of_lt hle v _ h
    · exact (totalWedge_add hle v _ 0).trans (_root_.map_zero _)
  funext n
  rw [Pi.smul_apply]
  match n with
  | 0 => exact ((congrArg _ (h0 0 (Nat.zero_le d))).trans (smul_zero _)).symm
  | n + 1 =>
    show differential k 𝔟 M n (totalWedge hle v c n) = _
    rcases lt_or_ge n d with h | h
    · rw [totalWedge_of_lt hle v c h, h0 _ h, smul_zero, _root_.map_zero]
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [totalWedge_add, differential_eq]
      refine (differential_volumeWedge (injective_inclusion hle) (exact_stepProj hle)
        (fun _ _ => rfl) hv hd (c p)).trans (congrArg _ ?_)
      refine Eq.trans ?_ (totalWedge_add hle v _ (p + 1)).symm
      rw [← differential_eq]
      rfl

section Functor

/-- The differential of the complex of continuous cochains. -/
theorem complex_d_val {𝔤 : Type v} [LieRing 𝔤] [LieAlgebra k 𝔤] [TopologicalSpace 𝔤]
    [IsTopologicalAddGroup 𝔤] [ContinuousLieBracket 𝔤] {M : Type w} [AddCommGroup M] [Module k M]
    [LieRingModule 𝔤 M] [LieModule k 𝔤 M] (hM : ∀ m : M, IsOpen {x : 𝔤 | ⁅x, m⁆ = 0}) {i j : ℤ}
    (h : i + 1 = j) (c : ofDegree k 𝔤 M i) :
    (show ofDegree k 𝔤 M j from ((complex k 𝔤 M hM).d i j).hom c).1 =
      totalDifferential k 𝔤 M c.1 := by
  subst h
  simp [complex]
  rfl

variable [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousLieBracket L]
  (h𝔞 : IsOpen (𝔞 : Set L)) [FiniteDimensional k (StepQuotient 𝔞 𝔟)]
  (hd : Module.finrank k (StepQuotient 𝔞 𝔟) = d)

attribute [local instance] scalarModule lieRingModule lieModule

include hd in
omit [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousLieBracket L] in
/-- The product commutes with maps of modules. -/
theorem totalWedge_mapCochains {M N : ModuleCat.{w} (UniversalEnvelopingAlgebra k L)} (f : M ⟶ N)
    (c : ∀ n : ℕ, 𝔞 [⋀^Fin n]→ₗ[k] M) :
    totalWedge hle v (mapCochains (toLieModuleHom 𝔞 f) c) =
      mapCochains (toLieModuleHom 𝔟 f) (totalWedge hle v c) := by
  funext n
  rcases lt_or_ge n d with h | h
  · rw [totalWedge_of_lt hle v _ h]
    show 0 = (toLieModuleHom 𝔟 f).toLinearMap.compAlternatingMapₗ k (totalWedge hle v c n)
    rw [totalWedge_of_lt hle v c h, _root_.map_zero]
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h
    show _ = (toLieModuleHom 𝔟 f).toLinearMap.compAlternatingMapₗ k (totalWedge hle v c (d + p))
    rw [totalWedge_add, totalWedge_add]
    refine (eq_volumeWedge (injective_inclusion hle) (exact_stepProj hle) v hd fun b a => ?_).symm
    refine (congrArg (toLieModuleHom 𝔟 f).toLinearMap (volumeWedge_append (injective_inclusion hle)
      (exact_stepProj hle) v (c p) b a)).trans ?_
    exact (toLieModuleHom 𝔟 f).toLinearMap.map_smul _ _

/-- **The structure map** of shifted complexes for two open subalgebras and a volume form on the
quotient that the smaller one kills. -/
def structureMap {D D' : ℤ} (hD : D' = D + d)
    (hv : ∀ (x : 𝔞) (b : Fin d → 𝔟), ∑ i, v (stepProj 𝔞 𝔟 ∘ Function.update b i
      ⁅LieSubalgebra.inclusion hle x, b i⁆) = 0) :
    cochains.{u, v, w} 𝔞 ⋙ shiftFunctor _ D ⟶ cochains 𝔟 ⋙ shiftFunctor _ D' where
  app M :=
    { f i := ModuleCat.ofHom ((totalWedge hle v).restrict (p := ofDegree k 𝔞 M.obj (i + D))
          (q := ofDegree k 𝔟 M.obj (i + D')) fun c hc => by
        have := totalWedge_mem hle v h𝔞 hc
        rwa [add_assoc, ← hD] at this)
      comm' i j hij := by
        subst hD
        have hij : i + 1 = j := hij
        refine ModuleCat.hom_ext (LinearMap.ext fun c => Subtype.ext ?_)
        have h1 := complex_d_val (k := k) (𝔤 := 𝔟) (M := M.obj)
          (fun m => (M.property m).preimage continuous_subtype_val)
          (show i + (D + d) + 1 = j + (D + d) by omega)
        have h2 := complex_d_val (k := k) (𝔤 := 𝔞) (M := M.obj)
          (fun m => (M.property m).preimage continuous_subtype_val)
          (show i + D + 1 = j + D by omega)
        have h3 := totalDifferential_totalWedge hle v hv hd c.1
        have h4 : ∀ z : ∀ n : ℕ, 𝔟 [⋀^Fin n]→ₗ[k] M.obj, (d : ℤ).negOnePow • (-1 : ℤ) ^ d • z = z :=
          fun z => by
            rw [Units.smul_def, Int.coe_negOnePow_natCast, smul_smul, ← pow_add,
              Even.neg_one_pow ⟨d, rfl⟩, one_smul]
        rcases Int.units_eq_one_or D.negOnePow with h | h <;>
          rcases Int.units_eq_one_or (d : ℤ).negOnePow with h' | h' <;>
            simp only [Functor.comp_obj, CochainComplex.shiftFunctor_obj_d', Int.negOnePow_add, h,
              h', one_mul, mul_one, neg_mul, neg_neg, Units.neg_smul, one_smul] at h4 ⊢
        · exact (h1 _).trans ((h3.trans (h4 _)).trans (congrArg (totalWedge hle v) (h2 c).symm))
        · exact (congrArg Neg.neg ((h1 _).trans h3)).trans
            ((h4 _).trans (congrArg (totalWedge hle v) (h2 c).symm))
        · exact (congrArg Neg.neg ((h1 _).trans (h3.trans (h4 _)))).trans
            ((_root_.map_neg (totalWedge hle v) _).symm.trans
              (congrArg (fun z => totalWedge hle v (-z)) (h2 c).symm))
        · exact ((h1 _).trans (h3.trans (neg_eq_iff_eq_neg.1 (h4 _)))).trans
            ((_root_.map_neg (totalWedge hle v) _).symm.trans
              (congrArg (fun z => totalWedge hle v (-z)) (h2 c).symm)) }
  naturality M N f := HomologicalComplex.hom_ext _ _ fun i =>
    ModuleCat.hom_ext (LinearMap.ext fun c => Subtype.ext
      (totalWedge_mapCochains hle v hd f.hom c.1))

end Functor

end ComplementaryLemmas.SemiInfinite
