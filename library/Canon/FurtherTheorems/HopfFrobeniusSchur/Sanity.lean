import Canon.FurtherTheorems.HopfFrobeniusSchur
import Canon.Hopf.Irreducible.Sanity
import Canon.Lemmas.Hopf.LarsonSweedler
import Canon.Lemmas.StandardForms.FrobeniusSchur.CharacterSum
import Canon.RepresentationTheory.FiniteGroup.Character.Degree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RepresentationTheory.Character
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Tests for the irreducible characters of an algebra

* Values: the traces of the factors, for a product of matrix algebras; the homomorphisms to the
  field, for a commutative algebra over an algebraically closed field; the trace of the extension,
  for a finite extension of fields; the characters of the irreducible representations of `G`, for
  the group algebra of `G`, and their number for an abelian group.
* Properties: an irreducible representation on any space of finite dimension has its character in
  the set; the characters of a semisimple algebra over an algebraically closed field are finitely
  many, linearly independent, and give the trace of left multiplication; for a Hopf algebra of
  finite dimension the set is stable under composition with the antipode.
* Twice the trace of a matrix is the character of a representation that is not irreducible, and
  does not belong to the set.
-/

namespace FurtherTheorems.HopfFrobeniusSchur

universe u v

open SplitAlgebra StandardForms.FrobeniusSchur

section General

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- The character of an irreducible representation on any space of finite dimension belongs to
`Irr(A)`. -/
theorem trace_comp_mem_irreducibleCharacters {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {ρ : A →ₐ[k] Module.End k V} (hρ : Hopf.IsIrreducibleRep ρ) :
    LinearMap.trace k V ∘ₗ ρ.toLinearMap ∈ irreducibleCharacters k A := by
  let e := (Module.finBasis k V).equivFun
  have he : ∀ a v, e.conjAlgEquiv k (ρ a) v = e (ρ a (e.symm v)) := fun a v => rfl
  refine ⟨Module.finrank k V, (e.conjAlgEquiv k).toAlgHom.comp ρ, ⟨?_, fun W hW => ?_⟩, fun a => ?_⟩
  · have := hρ.1
    exact e.symm.toEquiv.nontrivial
  · have h := hρ.2 (W.comap e.toLinearMap) fun a v hv => by
      have := hW a _ hv
      simpa [he] using this
    rcases h with h | h
    · left
      refine (Submodule.eq_bot_iff W).2 fun w hw => ?_
      have : e.symm w ∈ W.comap e.toLinearMap := by simpa using hw
      rw [h, Submodule.mem_bot] at this
      simpa using this
    · right
      refine Submodule.eq_top_iff'.2 fun w => ?_
      have : e.symm w ∈ W.comap e.toLinearMap := h ▸ Submodule.mem_top
      simpa using this
  · exact (LinearMap.trace_conj' (ρ a) e).symm

/-- An irreducible character takes the same value at `a * b` and at `b * a`. -/
theorem map_mul_comm_of_mem_irreducibleCharacters {χ : Module.Dual k A}
    (hχ : χ ∈ irreducibleCharacters k A) (a b : A) : χ (a * b) = χ (b * a) := by
  obtain ⟨n, ρ, -, h⟩ := hχ
  rw [h, h, map_mul ρ, map_mul ρ, LinearMap.trace_mul_comm]

end General

section Split

variable {k A ι : Type*} [Field k] [Ring A] [Algebra k A] {d : ι → ℕ} [∀ i, NeZero (d i)]

/-- The irreducible characters of a product of matrix algebras are the traces of the factors. -/
theorem irreducibleCharacters_eq_range_blockTrace [Finite ι]
    (e : A ≃ₐ[k] Π i, Matrix (Fin (d i)) (Fin (d i)) k) :
    irreducibleCharacters k A = Set.range (blockTrace e) := by
  ext χ
  constructor
  · rintro ⟨n, ρ, hρ, hχ⟩
    obtain ⟨i, f, hf⟩ := exists_blockRep_equiv e ρ hρ
    refine ⟨i, LinearMap.ext fun a => ?_⟩
    rw [hχ, ← trace_blockRep, ← LinearMap.trace_conj' (blockRep e i a) f]
    exact congrArg _ (LinearMap.ext fun v => by simp [LinearEquiv.conj_apply, ← hf])
  · rintro ⟨i, rfl⟩
    exact ⟨d i, blockRep e i, isIrreducibleRep_blockRep e i, fun a => (trace_blockRep e i a).symm⟩

/-- The algebra of `n × n` matrices has one irreducible character, the trace. -/
theorem irreducibleCharacters_matrix (k : Type*) [Field k] (n : ℕ) [NeZero n] :
    irreducibleCharacters k (Matrix (Fin n) (Fin n) k) = {Matrix.traceLinearMap (Fin n) k k} := by
  rw [irreducibleCharacters_eq_range_blockTrace (d := fun _ => n)
    (AlgEquiv.funUnique k Unit (Matrix (Fin n) (Fin n) k)).symm, Set.range_unique]
  rfl

/-- Twice the trace of an `n × n` matrix, the character of the sum of two copies of `k ^ n`, is not an
irreducible character. -/
theorem two_smul_trace_notMem_irreducibleCharacters (k : Type*) [Field k] (n : ℕ) [NeZero n] :
    (2 : k) • Matrix.traceLinearMap (Fin n) k k ∉
      irreducibleCharacters k (Matrix (Fin n) (Fin n) k) := by
  rw [irreducibleCharacters_matrix, Set.mem_singleton_iff]
  intro h
  have h1 : (2 : k) = 1 := by simpa using LinearMap.congr_fun h (Matrix.single 0 0 1)
  exact one_ne_zero (α := k) (by linear_combination h1)

/-- The irreducible characters of a semisimple algebra of finite dimension over an algebraically
closed field are finitely many, and linearly independent. So the zero form, a sum of two irreducible
characters and a multiple of one are not irreducible characters. -/
theorem finite_and_linearIndependent_irreducibleCharacters (k A : Type*) [Field k] [IsAlgClosed k]
    [Ring A] [Algebra k A] [FiniteDimensional k A] [IsSemisimpleRing A] :
    (irreducibleCharacters k A).Finite ∧
      LinearIndependent k (Subtype.val : irreducibleCharacters k A → Module.Dual k A) := by
  classical
  obtain ⟨m, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k A
  rw [irreducibleCharacters_eq_range_blockTrace e]
  refine ⟨Set.finite_range _, LinearIndependent.linearIndepOn_id ?_⟩
  refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
  have := LinearMap.congr_fun hc (blockUnit e i)
  simpa [blockTrace_blockUnit] using this

/-- The trace of left multiplication on a semisimple algebra of finite dimension over an
algebraically closed field is the sum of `χ 1 * χ` over the irreducible characters. -/
theorem trace_mulLeft_eq_finsum_irreducibleCharacters {k A : Type*} [Field k] [IsAlgClosed k]
    [Ring A] [Algebra k A] [FiniteDimensional k A] [IsSemisimpleRing A] (a : A) :
    LinearMap.trace k A (LinearMap.mulLeft k a) =
      ∑ᶠ χ ∈ irreducibleCharacters k A, χ 1 * χ a := by
  classical
  obtain ⟨m, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k A
  have hinj : Function.Injective (blockTrace e) := fun i j h => by
    have := LinearMap.congr_fun h (blockUnit e i)
    rw [blockTrace_blockUnit, blockTrace_blockUnit, if_pos rfl] at this
    by_contra hij
    rw [if_neg (Ne.symm hij)] at this
    exact one_ne_zero this
  rw [irreducibleCharacters_eq_range_blockTrace e, finsum_mem_range hinj,
    finsum_eq_sum_of_fintype, trace_mulLeft_eq_sum e a]
  simp [blockTrace_one]

end Split

section Commutative

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- Over an algebraically closed field the irreducible characters of a commutative algebra are its
homomorphisms to the field. -/
theorem irreducibleCharacters_of_comm [IsAlgClosed k] :
    irreducibleCharacters k A = Set.range (AlgHom.toLinearMap : (A →ₐ[k] k) → A →ₗ[k] k) := by
  ext χ
  constructor
  · rintro ⟨n, ρ, hρ, hχ⟩
    have := hρ.1
    have hs : ∀ a, ∃ c : k, ρ a = c • LinearMap.id := fun a => by
      obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (ρ a)
      refine ⟨c, ?_⟩
      have h := hρ.2 (Module.End.eigenspace (ρ a) c) fun b v hv => by
        rw [Module.End.mem_eigenspace_iff] at hv ⊢
        rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hv,
          map_smul]
      have htop := h.resolve_left hc
      exact LinearMap.ext fun v => Module.End.mem_eigenspace_iff.1 (htop ▸ Submodule.mem_top)
    obtain ⟨v, hv⟩ := exists_ne (0 : Fin n → k)
    have hspan : k ∙ v = ⊤ := (hρ.2 (k ∙ v) fun a w hw => by
      obtain ⟨c, hc⟩ := hs a
      rw [hc]
      exact Submodule.smul_mem _ c hw).resolve_left (by simpa using hv)
    have hn : (Module.finrank k (Fin n → k) : k) = 1 := by
      rw [← finrank_top, ← hspan, finrank_span_singleton hv, Nat.cast_one]
    have htr : ∀ c : k, LinearMap.trace k (Fin n → k) (c • LinearMap.id) = c := fun c => by
      rw [map_smul, LinearMap.trace_id, hn, smul_eq_mul, mul_one]
    refine ⟨AlgHom.ofLinearMap χ ?_ fun a b => ?_, rfl⟩
    · rw [hχ, map_one, Module.End.one_eq_id, LinearMap.trace_id, hn]
    · obtain ⟨c, hc⟩ := hs a
      obtain ⟨c', hc'⟩ := hs b
      rw [hχ, hχ, hχ, map_mul, hc, hc', htr, htr, ← htr (c * c')]
      exact congrArg _ (LinearMap.ext fun w => (mul_smul c c' w).symm)
  · rintro ⟨f, rfl⟩
    refine ⟨1, Hopf.scalarRep 1 f, (Hopf.isIrreducibleRep_scalarRep_iff 1 f).2 rfl, fun a => ?_⟩
    simp [Hopf.scalarRep_apply]

/-- A finite extension `L` of the field `k`, as an algebra over `k`, has one irreducible character,
the trace of the extension. It is the character of `L` itself, which splits over a larger field. -/
theorem irreducibleCharacters_field (k L : Type*) [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] : irreducibleCharacters k L = {Algebra.trace k L} := by
  ext χ
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, ρ, hρ, hχ⟩
    have := hρ.1
    obtain ⟨v, hv⟩ := exists_ne (0 : Fin n → k)
    let f : L →ₗ[k] (Fin n → k) := LinearMap.applyₗ v ∘ₗ ρ.toLinearMap
    have hf : ∀ a b, f (a * b) = ρ a (f b) := fun a b => by simp [f]
    have hinj : LinearMap.ker f = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun a ha => ?_
      by_contra h0
      apply hv
      have h1 : f (a⁻¹ * a) = 0 := by rw [hf, LinearMap.mem_ker.1 ha, map_zero]
      rw [inv_mul_cancel₀ h0] at h1
      simpa [f] using h1
    have hsurj : LinearMap.range f = ⊤ := (hρ.2 _ (by
      rintro a _ ⟨b, rfl⟩
      exact ⟨a * b, hf a b⟩)).resolve_left fun h => hv (by
        have : f 1 ∈ LinearMap.range f := LinearMap.mem_range_self f 1
        rw [h, Submodule.mem_bot] at this
        simpa [f] using this)
    let e : L ≃ₗ[k] (Fin n → k) := LinearEquiv.ofBijective f
      ⟨LinearMap.ker_eq_bot.1 hinj, LinearMap.range_eq_top.1 hsurj⟩
    refine LinearMap.ext fun a => ?_
    rw [hχ, Algebra.trace_apply, ← LinearMap.trace_conj' (Algebra.lmul k L a) e]
    refine congrArg _ (LinearMap.ext fun w => ?_)
    obtain ⟨b, rfl⟩ := e.surjective w
    rw [LinearEquiv.conj_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact (hf a b).symm
  · rintro rfl
    have h : Hopf.IsIrreducibleRep (Algebra.lmul k L) :=
      (Hopf.isIrreducibleRep_iff_forall_exists _).2 ⟨inferInstance, fun v hv w =>
        ⟨w * v⁻¹, by simp [hv]⟩⟩
    exact trace_comp_mem_irreducibleCharacters h

end Commutative

section Group

/-- For the group algebra `k[G]` the irreducible characters are, as functions on `G`, the
characters of the irreducible representations of `G`. -/
theorem mem_irreducibleCharacters_monoidAlgebra_iff {k G : Type*} [Field k] [Group G]
    (χ : Module.Dual k (MonoidAlgebra k G)) :
    χ ∈ irreducibleCharacters k (MonoidAlgebra k G) ↔
      ∃ (n : ℕ) (ρ : Representation k G (Fin n → k)), ρ.IsIrreducible ∧
        ∀ g, χ (MonoidAlgebra.of k G g) = ρ.character g := by
  constructor
  · rintro ⟨n, ρ, hρ, h⟩
    let σ : Representation k G (Fin n → k) := (ρ : _ →* _).comp (MonoidAlgebra.of k G)
    have hσ : σ.asAlgebraHom = ρ :=
      (MonoidAlgebra.lift k (Module.End k (Fin n → k)) G).apply_symm_apply ρ
    exact ⟨n, σ, by rwa [← Hopf.isIrreducibleRep_asAlgebraHom_iff, hσ], fun g => h _⟩
  · rintro ⟨n, ρ, hρ, h⟩
    convert trace_comp_mem_irreducibleCharacters
      ((Hopf.isIrreducibleRep_asAlgebraHom_iff ρ).2 hρ)
    refine MonoidAlgebra.lhom_ext' fun g => LinearMap.ext_ring ?_
    have := h g
    simp only [Representation.character, MonoidAlgebra.of_apply] at this
    simp [this]

/-- Restriction to `G` carries the irreducible characters of the group algebra `k[G]` to the set
`Representation.irr k G` of the irreducible characters of `G`. -/
theorem image_irreducibleCharacters_monoidAlgebra (k : Type u) (G : Type v) [Field k] [Group G] :
    (fun (χ : Module.Dual k (MonoidAlgebra k G)) g => χ (MonoidAlgebra.of k G g)) ''
      irreducibleCharacters k (MonoidAlgebra k G) = Representation.irr k G := by
  ext χ
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    obtain ⟨n, ρ, hρ, h⟩ := (mem_irreducibleCharacters_monoidAlgebra_iff φ).1 hφ
    exact ⟨Fin n → k, _, _, inferInstance, ρ, hρ, funext fun g => (h g).symm⟩
  · rintro ⟨V, _, _, _, ρ, hρ, rfl⟩
    refine ⟨_, trace_comp_mem_irreducibleCharacters
      ((Hopf.isIrreducibleRep_asAlgebraHom_iff ρ).2 hρ), funext fun g => ?_⟩
    simp [Representation.character]

/-- An abelian group of order `n` has `n` complex irreducible characters. -/
theorem ncard_irreducibleCharacters_of_commGroup (G : Type*) [CommGroup G] [Finite G] :
    (irreducibleCharacters ℂ (MonoidAlgebra ℂ G)).ncard = Nat.card G := by
  rw [irreducibleCharacters_of_comm, ← Set.image_univ, Set.ncard_image_of_injective _
    (fun f g h => AlgHom.toLinearMap_injective h), Set.ncard_univ,
    ← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ]
  exact Nat.card_congr ((MonoidAlgebra.lift ℂ ℂ G).symm.trans (MonoidHom.toHomUnitsMulEquiv).toEquiv)

end Group

section Hopf

open HopfAlgebra

/-- For a Hopf algebra of finite dimension with antipode `S`, the character `χ ∘ S` of the dual
module of an irreducible module with character `χ` is irreducible. -/
theorem comp_antipode_mem_irreducibleCharacters {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] {χ : Module.Dual k H} (hχ : χ ∈ irreducibleCharacters k H) :
    χ ∘ₗ antipode k ∈ irreducibleCharacters k H := by
  obtain ⟨n, ρ, hρ, h⟩ := hχ
  have := hρ.1
  have hirr : Hopf.IsIrreducibleRep (Hopf.dualRep ρ) := by
    refine ⟨inferInstance, fun W hW => ?_⟩
    have hW' : W.dualCoannihilator.dualAnnihilator = W :=
      Subspace.dualCoannihilator_dualAnnihilator_eq
    rcases hρ.2 W.dualCoannihilator fun a v hv => by
      obtain ⟨b, rfl⟩ := (Hopf.antipode_bijective k H).2 a
      rw [Submodule.mem_dualCoannihilator] at hv ⊢
      exact fun φ hφ => hv _ (hW b φ hφ) with h0 | h0
    · right
      rw [← hW', h0, Submodule.dualAnnihilator_bot]
    · left
      rw [← hW', h0, Submodule.dualAnnihilator_top]
  convert trace_comp_mem_irreducibleCharacters hirr
  refine LinearMap.ext fun a => ?_
  rw [LinearMap.comp_apply, h, ← LinearMap.trace_transpose']
  rfl

end Hopf

end FurtherTheorems.HopfFrobeniusSchur
