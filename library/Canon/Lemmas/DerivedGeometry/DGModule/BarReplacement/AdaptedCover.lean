import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.ScalarSpan
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection

/-!
# The free module on a basis of a dg module over a field

Over a dg algebra over a field `k`, a homogeneous `k`-basis of a dg module that is adapted to the
cycles gives a semifree module over it, with the differential of the module on the generators, and
a section of the map to the module with values in the combinations with scalar coefficients.

## Main definitions and results

* `DerivedGeometry.AdaptedCover M` and `DerivedGeometry.exists_adaptedCover`.
-/

universe u v

open CategoryTheory DerivedGeometry.SemifreeModule

namespace DerivedGeometry

/-- A semifree module over a dg module with generators of rank at most one and a section with
values in the combinations of generators with scalar coefficients, inverse to the map on these. -/
structure AdaptedCover {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} (M : DGModule A) where
  /-- The semifree module. -/
  L : SemifreeModule A
  /-- The map to the module. -/
  map : L.toDGModule ⟶ M
  /-- The section. -/
  sec : M.carrier →+ L.toDGModule.carrier
  sec_mem : ∀ {n : ℤ} {x : M.carrier}, x ∈ M.deg n → sec x ∈ L.toDGModule.deg n
  sec_mem_scalarSpan : ∀ x, sec x ∈ L.scalarSpan
  map_sec : ∀ x, map.toLinearMap (sec x) = x
  sec_map : ∀ {x}, x ∈ L.scalarSpan → sec (map.toLinearMap x) = x
  differential_mem_scalarSpan : ∀ i, L.differential i ∈ L.scalarSpan
  rank_le_one : ∀ i, L.rank i ≤ 1

/-- The section commutes with the differentials. -/
theorem AdaptedCover.d_sec {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {M : DGModule A}
    (R : AdaptedCover M) (x : M.carrier) : R.L.toDGModule.d (R.sec x) = R.sec (M.d x) := by
  have h := R.sec_map (R.L.d_mem_scalarSpan R.differential_mem_scalarSpan (R.sec_mem_scalarSpan x))
  rw [R.map.map_d, R.map_sec] at h
  exact h.symm

variable {k : Type v} [Field k] {A : DGAlgCat.{u} k} (M : DGModule A)

/-- Over a field every dg module has an adapted cover. -/
theorem exists_adaptedCover : Nonempty (AdaptedCover M) := by
  classical
  let : Module k M.carrier := Module.compHom M.carrier (algebraMap k A.carrier)
  have hsmul : ∀ (c : k) (x : M.carrier), c • x = algebraMap k A.carrier c • x := fun _ _ => rfl
  let deg : ℤ → Submodule k M.carrier := fun n =>
    { toAddSubmonoid := (M.deg n).toAddSubmonoid
      smul_mem' := fun c x hx => by
        rw [hsmul]
        have h := M.smul_mem (SetLike.algebraMap_mem_graded A.deg c) hx
        rwa [zero_add] at h }
  have hint : DirectSum.IsInternal deg := M.isInternal
  let dlin : M.carrier →ₗ[k] M.carrier :=
    { toFun := M.d
      map_add' := map_add M.d
      map_smul' := fun c x => by
        rw [RingHom.id_apply, hsmul, hsmul, M.d_smul x (SetLike.algebraMap_mem_graded A.deg c),
          d_algebraMap_eq_zero, zero_smul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul] }
  let Z : ∀ n, Submodule k (deg n) := fun n => (LinearMap.ker dlin).comap (deg n).subtype
  choose W hW using fun n => (Z n).exists_isCompl
  let v : ∀ n, Module.Basis _ k (deg n) := fun n =>
    ((Module.Basis.ofVectorSpace k (Z n)).prod (Module.Basis.ofVectorSpace k (W n))).map
      (Submodule.prodEquivOfIsCompl (Z n) (W n) (hW n))
  let b := hint.collectedBasis v
  have hbmem : ∀ i, b i ∈ M.deg i.1 := hint.collectedBasis_mem v
  have hinl : ∀ n z, M.d (b ⟨n, Sum.inl z⟩) = 0 := fun n z => by
    rw [show b ⟨n, Sum.inl z⟩ = ((v n (Sum.inl z)).1 : M.carrier) from
      congrFun (hint.collectedBasis_coe v) ⟨n, Sum.inl z⟩]
    have : v n (Sum.inl z) = ((Module.Basis.ofVectorSpace k (Z n)) z : deg n) := by
      simp [v]
    rw [this]
    exact ((Module.Basis.ofVectorSpace k (Z n)) z).2
  let sec : M.carrier →+ _ :=
    (Finsupp.mapRange.addMonoidHom (algebraMap k A.carrier).toAddMonoidHom).comp
      b.repr.toLinearMap.toAddMonoidHom
  have hsec : ∀ x i, sec x i = algebraMap k A.carrier (b.repr x i) := fun x i => by simp [sec]
  have hsec_smul : ∀ (c : k) x, sec (c • x) = algebraMap k A.carrier c • sec x := fun c x => by
    refine Finsupp.ext fun i => ?_
    rw [hsec, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, hsec, smul_eq_mul, smul_eq_mul,
      map_mul]
  have hsec_b : ∀ i, sec (b i) = Finsupp.single i 1 := fun i => by
    refine Finsupp.ext fun j => ?_
    rw [hsec, b.repr_self, Finsupp.single_apply, Finsupp.single_apply]
    split <;> simp
  have hsec_mem : ∀ {n : ℤ} {x : M.carrier}, x ∈ M.deg n → ∀ i, i.1 ≠ n → sec x i = 0 := by
    rintro n x hx ⟨m, a⟩ h
    rw [hsec, hint.collectedBasis_repr_of_mem_ne v (Ne.symm h) hx, map_zero]
  have hsec_deg : ∀ {n : ℤ} {x : M.carrier}, x ∈ M.deg n →
      ∀ i, sec x i ∈ A.deg (n - i.1) := by
    intro n x hx i
    rcases eq_or_ne i.1 n with h | h
    · rw [h, sub_self, hsec]
      exact SetLike.algebraMap_mem_graded A.deg _
    · rw [hsec_mem hx i h]
      exact zero_mem _
  have hd_sec : ∀ x, extendD A (fun i => sec (M.d (b i))) (sec x) = sec (M.d x) := by
    intro x
    have key : ∀ c : _ →₀ k,
        extendD A (fun i => sec (M.d (b i)))
            (c.mapRange (algebraMap k A.carrier) (map_zero _)) =
          sec (dlin (Finsupp.linearCombination k b c)) := by
      intro c
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add c c' hc hc' =>
        rw [Finsupp.mapRange_add (map_add _), map_add, hc, hc', map_add, map_add, map_add]
      | single i c =>
        rw [Finsupp.mapRange_single, extendD_single, d_algebraMap_eq_zero, Finsupp.single_zero,
          zero_add, Twist.twist_apply (SetLike.algebraMap_mem_graded A.deg c), Int.negOnePow_zero,
          Units.val_one, one_smul, Finsupp.linearCombination_single, map_smul, hsec_smul]
        rfl
    have h := key (b.repr x)
    rw [b.linearCombination_repr] at h
    exact h
  let L : SemifreeModule A :=
    { basis := Σ n : ℤ, Module.Basis.ofVectorSpaceIndex k (Z n) ⊕
        Module.Basis.ofVectorSpaceIndex k (W n)
      degree := fun i => i.1
      rank := fun i => Sum.elim (fun _ => 0) (fun _ => 1) i.2
      differential := fun i => sec (M.d (b i))
      differential_mem := fun i j => hsec_deg (M.d_mem (hbmem i)) j
      rank_lt := by
        rintro ⟨n, z | w⟩ ⟨m, a⟩ h
        · exact absurd (by rw [hinl, map_zero]; rfl) h
        · cases a with
          | inl z => exact Nat.zero_lt_one
          | inr a =>
            refine absurd ?_ h
            have hmem := M.d_mem (hbmem ⟨n, Sum.inr w⟩)
            rcases eq_or_ne m (n - 1) with rfl | hm
            · rw [hsec, hint.collectedBasis_repr_of_mem v hmem]
              have hz : (⟨M.d (b ⟨n, Sum.inr w⟩), hmem⟩ : deg (n - 1)) ∈ Z (n - 1) := M.d_d _
              simp only [v, Module.Basis.map_repr, LinearEquiv.trans_apply,
                Module.Basis.prod_repr_inr]
              rw [(Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero _ _ (hW _)).2 hz]
              simp
            · exact hsec_mem hmem _ hm
      differential_sq := fun i => by rw [hd_sec, M.d_d, map_zero] }
  have hext : ∀ c : L.basis →₀ k,
      L.extend M b (c.mapRange (algebraMap k A.carrier) (map_zero _)) =
        Finsupp.linearCombination k b c := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c c' hc hc' => rw [Finsupp.mapRange_add (map_add _), map_add, hc, hc', map_add]
    | single i c =>
      rw [Finsupp.mapRange_single, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, hsmul]
  have hext_sec : ∀ x, L.extend M b (sec x) = x := fun x =>
    (hext (b.repr x)).trans (b.linearCombination_repr x)
  let map := L.lift b hbmem fun i => (hext_sec _).symm
  have hmap : ∀ x, map.toLinearMap x = L.extend M b x := fun _ => rfl
  refine ⟨{
    L := L
    map := map
    sec := sec
    sec_mem := fun hx i => hsec_deg hx i
    sec_mem_scalarSpan := fun x i => ⟨b.repr x i, (hsec x i).symm⟩
    map_sec := hext_sec
    sec_map := fun {x} hx => ?_
    differential_mem_scalarSpan := fun i j => ⟨_, (hsec _ j).symm⟩
    rank_le_one := fun i => by rcases i with ⟨n, z | w⟩ <;> simp [L] }⟩
  rw [hmap]
  let x' : L.basis →₀ A.carrier := x
  have hx' : x' = ∑ j ∈ x'.support, Finsupp.single j (x' j) := x'.sum_single.symm
  change sec (L.extend M b x') = x'
  rw [hx', map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨c, hc⟩ := hx j
  rw [show x' j = algebraMap k A.carrier c from hc.symm, Finsupp.linearCombination_single,
    ← hsmul, hsec_smul, hsec_b, Finsupp.smul_single, smul_eq_mul, mul_one]

end DerivedGeometry
