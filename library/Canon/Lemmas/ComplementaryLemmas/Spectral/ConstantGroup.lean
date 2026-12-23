import Mathlib.GroupTheory.Torsion
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Constant group schemes and the Prüfer group

Let `k` be a commutative ring and `S` a finite set. A map of `k`-algebras from the functions on `S`
to `B` is the same as a locally constant map from the spectrum of `B` to `S`. If `S` is the set of
homomorphisms from a finite abelian group `M` to a group `T`, such a map is a homomorphism from `M`
to the locally constant functions on the spectrum with values in `T`. So the functions on the dual
of `M` corepresent the `M`-torsion of the constant sheaf `T`. For the `p`-primary part `T` of
`ℚ / ℤ` this sheaf is the constant `p`-divisible group.

## Main definitions and results

* `ComplementaryLemmas.Spectral.pointEquiv k S B`: the maps of algebras from the functions on `S` to `B`
  are the locally constant maps from the spectrum of `B` to `S`; `pointMap_comp` and
  `pointMap_comp_precompAlgHom`: this is natural.
* `ComplementaryLemmas.Spectral.constantGroupEquiv M T k B`: the maps of algebras from the functions on the
  homomorphisms from `M` to `T` are the homomorphisms from `M` to the locally constant functions
  with values in `T`; `constantGroupEquiv_comp` and `constantGroupEquiv_comp_precompAlgHom`: this is
  natural.
* `ComplementaryLemmas.Spectral.Prufer p`: the `p`-primary part of `ℚ / ℤ`. It has finitely many
  homomorphisms from a finite group (`finite_hom_prufer`), and the locally constant functions with
  values in it are killed by powers of `p` on a compact space (`exists_pow_nsmul_locallyConstant`)
  and divisible by `p` (`exists_nsmul_eq_locallyConstant`).
-/

universe u v w

open PrimeSpectrum

namespace ComplementaryLemmas.Spectral

section Points

variable {k : Type u} [CommRing k] {S : Type w} [Fintype S] [DecidableEq S] {B : Type v}
  [CommRing B] [Algebra k B]

/-- The images of the indicator functions are complete orthogonal idempotents. -/
theorem completeOrthogonalIdempotents_single (φ : (S → k) →ₐ[k] B) :
    CompleteOrthogonalIdempotents fun s => φ (Pi.single s 1) :=
  (CompleteOrthogonalIdempotents.single fun _ : S => k).map φ.toRingHom

/-- Exactly one indicator function is invertible at a prime ideal. -/
theorem existsUnique_single_notMem (φ : (S → k) →ₐ[k] B) (q : PrimeSpectrum B) :
    ∃! s, φ (Pi.single s 1) ∉ q.asIdeal := by
  have h := completeOrthogonalIdempotents_single φ
  obtain ⟨s, hs⟩ : ∃ s, φ (Pi.single s 1) ∉ q.asIdeal := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    exact q.asIdeal.ne_top_iff_one.1 q.2.ne_top
      (h.complete ▸ Submodule.sum_mem q.asIdeal fun s _ => hc s)
  refine ⟨s, hs, fun t ht => by_contra fun hst => ?_⟩
  exact (q.2.mem_or_mem ((h.ortho hst).symm ▸ q.asIdeal.zero_mem :
    φ (Pi.single t 1) * φ (Pi.single s 1) ∈ q.asIdeal)).elim ht hs

/-- The map from the spectrum of `B` to the finite set `S` that belongs to a map of algebras from
the functions on `S` to `B`: a prime ideal is sent to the point whose indicator function is
invertible there. -/
noncomputable def pointMap (φ : (S → k) →ₐ[k] B) : LocallyConstant (PrimeSpectrum B) S where
  toFun q := (existsUnique_single_notMem φ q).choose
  isLocallyConstant := by
    refine IsLocallyConstant.iff_isOpen_fiber.2 fun s => ?_
    convert (basicOpen (φ (Pi.single s 1))).2 using 1
    ext q
    exact ⟨fun h => h ▸ (existsUnique_single_notMem φ q).choose_spec.1,
      fun h => ((existsUnique_single_notMem φ q).choose_spec.2 s h).symm⟩

/-- The point of a prime ideal is the one whose indicator function is invertible there. -/
theorem pointMap_apply_eq_iff (φ : (S → k) →ₐ[k] B) (q : PrimeSpectrum B) (s : S) :
    pointMap φ q = s ↔ φ (Pi.single s 1) ∉ q.asIdeal :=
  ⟨fun h => h ▸ (existsUnique_single_notMem φ q).choose_spec.1,
    fun h => ((existsUnique_single_notMem φ q).choose_spec.2 s h).symm⟩

/-- A map of algebras from the functions on a finite set is determined by its values on the
indicator functions. -/
theorem algHom_ext_single {φ ψ : (S → k) →ₐ[k] B}
    (h : ∀ s, φ (Pi.single s 1) = ψ (Pi.single s 1)) : φ = ψ :=
  AlgHom.toLinearMap_injective (LinearMap.pi_ext' fun s => LinearMap.ext_ring (h s))

/-- The map of algebras that belongs to complete orthogonal idempotents. -/
def algHomOfIdempotents (k : Type u) [CommRing k] [Algebra k B] {e : S → B}
    (he : CompleteOrthogonalIdempotents e) : (S → k) →ₐ[k] B :=
  AlgHom.ofLinearMap (Fintype.linearCombination k e)
    (by simp [Fintype.linearCombination_apply, he.complete]) fun f g => by
      simp only [Fintype.linearCombination_apply, Finset.sum_mul_sum, smul_mul_smul_comm,
        he.toOrthogonalIdempotents.mul_eq, smul_ite, smul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, Pi.mul_apply]

/-- The map that belongs to complete orthogonal idempotents sends indicator functions to them. -/
theorem algHomOfIdempotents_single {e : S → B} (he : CompleteOrthogonalIdempotents e) (s : S) :
    algHomOfIdempotents k he (Pi.single s 1) = e s := by
  change Fintype.linearCombination k e (Pi.single s 1) = e s
  simp

/-- The maps of algebras from the functions on a finite set `S` to `B` are the locally constant maps
from the spectrum of `B` to `S`. -/
theorem bijective_pointMap : Function.Bijective (pointMap : ((S → k) →ₐ[k] B) → _) := by
  constructor
  · intro φ ψ h
    refine algHom_ext_single fun s => basicOpen_injOn_isIdempotentElem
      ((completeOrthogonalIdempotents_single φ).idem s)
      ((completeOrthogonalIdempotents_single ψ).idem s) (TopologicalSpace.Opens.ext (Set.ext ?_))
    intro q
    exact (pointMap_apply_eq_iff φ q s).symm.trans (h ▸ pointMap_apply_eq_iff ψ q s)
  · intro c
    have hc := fun s => exists_idempotent_basicOpen_eq_of_isClopen
      (c.isLocallyConstant.isClopen_fiber s)
    choose e he hce using hc
    have hmem : ∀ s q, e s ∉ q.asIdeal ↔ c q = s := fun s q => (Set.ext_iff.1 (hce s) q).symm
    have hor : OrthogonalIdempotents e := ⟨he, fun s t hst =>
      basicOpen_injOn_isIdempotentElem ((he s).mul (he t)) .zero
        (TopologicalSpace.Opens.ext (Set.ext fun q => by
          refine iff_of_false (fun h => ?_) fun h => h q.asIdeal.zero_mem
          exact hst (((hmem s q).1 fun h' => h (q.asIdeal.mul_mem_right _ h')).symm.trans
            ((hmem t q).1 fun h' => h (q.asIdeal.mul_mem_left _ h')))))⟩
    have hcomp : ∑ s, e s = 1 := basicOpen_injOn_isIdempotentElem
      (hor.isIdempotentElem_sum (s := Finset.univ)) .one
      (TopologicalSpace.Opens.ext (Set.ext fun q => by
        refine iff_of_true (fun h => (hmem (c q) q).2 rfl ?_)
          fun h => q.asIdeal.ne_top_iff_one.1 q.2.ne_top h
        have h' := q.asIdeal.mul_mem_left (e (c q)) h
        rwa [hor.mul_sum_of_mem (Finset.mem_univ _)] at h'))
    refine ⟨algHomOfIdempotents k ⟨hor, hcomp⟩, LocallyConstant.ext fun q => ?_⟩
    rw [pointMap_apply_eq_iff, algHomOfIdempotents_single]
    exact (hmem _ q).2 rfl

variable (k S B) in
/-- The maps of algebras from the functions on a finite set `S` to `B` are the locally constant maps
from the spectrum of `B` to `S`. -/
noncomputable def pointEquiv : ((S → k) →ₐ[k] B) ≃ LocallyConstant (PrimeSpectrum B) S :=
  .ofBijective _ bijective_pointMap

/-- The map from the spectrum is natural in the algebra. -/
theorem pointMap_comp {B' : Type*} [CommRing B'] [Algebra k B'] (g : B →ₐ[k] B')
    (φ : (S → k) →ₐ[k] B) (q : PrimeSpectrum B') :
    pointMap (g.comp φ) q = pointMap φ (comap g.toRingHom q) :=
  (pointMap_apply_eq_iff _ _ _).2 ((pointMap_apply_eq_iff φ (comap g.toRingHom q) _).1 rfl)

variable (k) in
/-- The map of algebras of functions that belongs to a map of sets. -/
def precompAlgHom {S' : Type*} (f : S → S') : (S' → k) →ₐ[k] (S → k) :=
  AlgHom.pi fun s => Pi.evalAlgHom k _ (f s)

/-- The map from the spectrum is natural in the finite set. -/
theorem pointMap_comp_precompAlgHom {S' : Type*} [Fintype S'] [DecidableEq S'] (f : S → S')
    (φ : (S → k) →ₐ[k] B) (q : PrimeSpectrum B) :
    pointMap (φ.comp (precompAlgHom k f)) q = f (pointMap φ q) := by
  rw [pointMap_apply_eq_iff]
  intro h
  refine (pointMap_apply_eq_iff φ q _).1 rfl ?_
  have e : Pi.single (pointMap φ q) (1 : k) =
      Pi.single (pointMap φ q) 1 * precompAlgHom k f (Pi.single (f (pointMap φ q)) 1) := by
    funext s
    by_cases hs : s = pointMap φ q
    · subst hs
      simp [precompAlgHom]
    · simp [hs]
  rw [e, map_mul]
  exact q.asIdeal.mul_mem_left _ h

end Points

/-! ### Homomorphisms to locally constant functions -/

section Hom

variable {X : Type*} [TopologicalSpace X] {M M' T : Type*} [AddCommGroup M] [AddCommGroup M']
  [AddCommGroup T]

/-- The homomorphisms from a finite group `M` to the locally constant functions with values in `T`
are the locally constant functions with values in the homomorphisms from `M` to `T`. -/
def homLocallyConstantEquiv [Finite M] :
    LocallyConstant X (M →+ T) ≃ (M →+ LocallyConstant X T) where
  toFun c := AddMonoidHom.mk' (fun m => c.map fun f => f m) fun m m' => by
    ext x
    exact map_add (c x) m m'
  invFun h :=
    { toFun := fun x => AddMonoidHom.mk' (fun m => h m x) fun m m' => by rw [map_add]; rfl
      isLocallyConstant := by
        refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
        have hm := fun m => (IsLocallyConstant.iff_eventually_eq _).1 (h m).isLocallyConstant x
        filter_upwards [Filter.eventually_all.2 hm] with y hy
        exact AddMonoidHom.ext hy }
  left_inv _ := rfl
  right_inv _ := rfl

variable (k : Type*) [CommRing k] (B : Type*) [CommRing B] [Algebra k B]

variable (M T) in
/-- Let `M` be a finite abelian group with finitely many homomorphisms to `T`. The maps of algebras
from the functions on the set of these homomorphisms to `B` are the homomorphisms from `M` to the
group of locally constant functions on the spectrum of `B` with values in `T`. -/
noncomputable def constantGroupEquiv [Finite M] [Finite (M →+ T)] :
    (((M →+ T) → k) →ₐ[k] B) ≃ (M →+ LocallyConstant (PrimeSpectrum B) T) :=
  letI := Fintype.ofFinite (M →+ T)
  letI := Classical.decEq (M →+ T)
  (pointEquiv k (M →+ T) B).trans homLocallyConstantEquiv

variable {k B}

/-- The equivalence is natural in the algebra. -/
theorem constantGroupEquiv_comp [Finite M] [Finite (M →+ T)] {B' : Type*} [CommRing B']
    [Algebra k B'] (g : B →ₐ[k] B') (φ : ((M →+ T) → k) →ₐ[k] B) (m : M) (q : PrimeSpectrum B') :
    constantGroupEquiv M T k B' (g.comp φ) m q =
      constantGroupEquiv M T k B φ m (comap g.toRingHom q) :=
  letI := Fintype.ofFinite (M →+ T)
  letI := Classical.decEq (M →+ T)
  congrArg (fun f : M →+ T => f m) (pointMap_comp g φ q)

/-- The equivalence is natural in the finite group. -/
theorem constantGroupEquiv_comp_precompAlgHom [Finite M] [Finite (M →+ T)] [Finite M']
    [Finite (M' →+ T)] (u : M' →+ M) (φ : ((M →+ T) → k) →ₐ[k] B) (m : M') (q : PrimeSpectrum B) :
    constantGroupEquiv M' T k B (φ.comp (precompAlgHom k fun f : M →+ T => f.comp u)) m q =
      constantGroupEquiv M T k B φ (u m) q :=
  letI := Fintype.ofFinite (M →+ T)
  letI := Classical.decEq (M →+ T)
  letI := Fintype.ofFinite (M' →+ T)
  letI := Classical.decEq (M' →+ T)
  congrArg (fun f : M' →+ T => f m)
    (pointMap_comp_precompAlgHom (fun f : M →+ T => f.comp u) φ q)

end Hom

/-! ### The Prüfer group -/

section Prufer

/-- If a group has finitely many elements killed by each positive number, there are finitely many
homomorphisms to it from a finite group. -/
theorem finite_hom_of_finite_torsion (M : Type*) [AddCommGroup M] [Finite M] {T : Type*}
    [AddCommGroup T] (h : ∀ n : ℕ, 0 < n → {t : T | n • t = 0}.Finite) : Finite (M →+ T) := by
  have := (h (Nat.card M) Nat.card_pos).to_subtype
  refine Finite.of_injective (fun f m => (⟨f m, ?_⟩ : {t : T | Nat.card M • t = 0}))
    fun f g hfg => ?_
  · change Nat.card M • f m = 0
    rw [← map_nsmul, card_nsmul_eq_zero', map_zero]
  · exact AddMonoidHom.ext fun m => congrArg Subtype.val (congrFun hfg m)

variable (p : ℕ)

/-- The `p`-primary part of `ℚ / ℤ`, in any universe. -/
abbrev Prufer : Type u := ULift.{u} (AddCommGroup.primaryComponent (AddCircle (1 : ℚ)) p)

variable {p}

/-- Every element of the Prüfer group is killed by a power of `p`. -/
theorem exists_pow_nsmul_prufer (t : Prufer.{u} p) : ∃ n : ℕ, p ^ n • t = 0 := by
  obtain ⟨t, n, hn⟩ := t
  exact ⟨n, ULift.ext _ _ (Subtype.ext hn)⟩

/-- The Prüfer group is divisible by `p`. -/
theorem exists_nsmul_eq_prufer (hp : p ≠ 0) (t : Prufer.{u} p) : ∃ s : Prufer.{u} p, p • s = t := by
  obtain ⟨t, n, hn⟩ := t
  obtain ⟨s, hs⟩ : ∃ s : AddCircle (1 : ℚ), p • s = t := by
    induction t using QuotientAddGroup.induction_on with | _ r => ?_
    refine ⟨((r / p : ℚ) : AddCircle (1 : ℚ)), ?_⟩
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ r (Nat.cast_ne_zero.2 hp)]
  refine ⟨⟨s, n + 1, ?_⟩, ULift.ext _ _ (Subtype.ext hs)⟩
  rw [pow_succ', mul_nsmul, hs, hn]

/-- There are finitely many homomorphisms from a finite group to the Prüfer group. -/
theorem finite_hom_prufer (M : Type*) [AddCommGroup M] [Finite M] : Finite (M →+ Prufer.{u} p) := by
  refine finite_hom_of_finite_torsion M fun n hn => ?_
  refine Set.Finite.of_injOn (f := fun t : Prufer.{u} p => (t.down : AddCircle (1 : ℚ)))
    (t := {t | n • t = 0}) ?_ ?_ (AddCircle.finite_torsion (1 : ℚ) hn)
  · intro t ht
    exact congrArg (fun t : Prufer.{u} p => (t.down : AddCircle (1 : ℚ))) ht
  · intro t _ s _ h
    exact ULift.ext _ _ (Subtype.ext h)

variable {X : Type*} [TopologicalSpace X]

/-- On a compact space every locally constant function with values in the Prüfer group is killed by
a power of `p`. -/
theorem exists_pow_nsmul_locallyConstant [CompactSpace X] (c : LocallyConstant X (Prufer.{u} p)) :
    ∃ n : ℕ, p ^ n • c = 0 := by
  choose n hn using exists_pow_nsmul_prufer (p := p)
  obtain ⟨N, hN⟩ := (c.range_finite.image n).bddAbove
  refine ⟨N, LocallyConstant.ext fun x => ?_⟩
  change p ^ N • c x = 0
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (hN ⟨c x, ⟨x, rfl⟩, rfl⟩)
  rw [hm, pow_add, mul_nsmul, hn, nsmul_zero]

/-- The locally constant functions with values in the Prüfer group are divisible by `p`. -/
theorem exists_nsmul_eq_locallyConstant (hp : p ≠ 0) (c : LocallyConstant X (Prufer.{u} p)) :
    ∃ d : LocallyConstant X (Prufer.{u} p), p • d = c := by
  choose f hf using exists_nsmul_eq_prufer (p := p) hp
  exact ⟨c.map f, LocallyConstant.ext fun x => hf (c x)⟩

end Prufer

end ComplementaryLemmas.Spectral
