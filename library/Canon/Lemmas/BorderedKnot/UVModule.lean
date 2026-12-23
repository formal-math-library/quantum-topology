/-
Bigraded complexes over F[U,V]/(UV) as bigraded modules with a differential.
-/
import Canon.Lemmas.BorderedKnot.HatQuotient
import Canon.Lemmas.BorderedKnot.HomologyPieces
import Canon.Lemmas.StatementNotions.BorderedKnot.HomologySplitting

/-!
# Bigraded complexes over `F[U, V] / (U V)`

A bigraded complex over `R = F[U, V] / (U V)` is a bigraded module over `R`, on which `U` and `V`
have bidegrees `(-2, -1)` and `(0, 1)`, with a differential of bidegree `(-1, 0)`.  If the module
has a finite homogeneous basis, the complex is given by the bidegrees of the basis and the
differential of the free module.  The hat homology is the homology of its quotient by `U` and `V`.

## Main results

* `BorderedKnot.BigradedUVComplex.exists_equiv_of_basis`: every bigraded complex with a finite
  homogeneous basis is given by such data.
* `BorderedKnot.BigradedUVComplex.exists_hatHomology_equiv`: the hat homology.
-/

namespace BorderedKnot.BigradedUVComplex

set_option maxSynthPendingDepth 3

/-- **Every bigraded complex with a finite homogeneous basis is given by its basis.**  Let `M` be a
module over `R = F[U, V] / (U V)` that is the direct sum of pieces `M (d, s)`, where `U` maps
`M (d, s)` to `M (d - 2, s - 1)` and `V` maps it to `M (d, s + 1)`, with a finite basis of
homogeneous elements, and let `D` be a differential of bidegree `(-1, 0)`. -/
theorem exists_equiv_of_basis {M ι : Type} [AddCommGroup M] [Module UVRing M] [Fintype ι]
    (piece : ℤ × ℚ → AddSubgroup M) (hM : DirectSum.IsInternal piece)
    (hU : ∀ d s, ∀ m ∈ piece (d, s), UVRing.U • m ∈ piece (d - 2, s - 1))
    (hV : ∀ d s, ∀ m ∈ piece (d, s), UVRing.V • m ∈ piece (d, s + 1))
    (b : Module.Basis ι UVRing M) (μ : ι → ℤ) (α : ι → ℚ) (hb : ∀ i, b i ∈ piece (μ i, α i))
    (D : M →ₗ[UVRing] M) (hD : D ∘ₗ D = 0)
    (hDp : ∀ d s, ∀ m ∈ piece (d, s), D m ∈ piece (d - 1, s)) :
    ∃ (C : BigradedUVComplex) (e : (C.Gen →₀ UVRing) ≃ₗ[UVRing] M), C.IsComplex ∧
      (∀ z, e (C.differential z) = D (e z)) ∧ ∀ d s z, z ∈ C.piece d s ↔ e z ∈ piece (d, s) := by
  classical
  let C : BigradedUVComplex :=
    ⟨ι, inferInstance, μ, α, b.repr.toLinearMap ∘ₗ D ∘ₗ b.repr.symm.toLinearMap⟩
  let e : (C.Gen →₀ UVRing) ≃ₗ[UVRing] M := b.repr.symm
  have he (z : C.Gen →₀ UVRing) : e (C.differential z) = D (e z) := b.repr.symm_apply_apply _
  have hmon (i : ι) (c d : ℕ) : (UVRing.U ^ c * UVRing.V ^ d) • b i ∈
      piece (μ i - 2 * c, α i - c + d) := by
    have h1 : ∀ d : ℕ, UVRing.V ^ d • b i ∈ piece (μ i, α i + d) := fun d => by
      induction d with
      | zero => simpa using hb i
      | succ n ih =>
        have := hV _ _ _ ih
        rw [smul_smul, ← pow_succ'] at this
        convert this using 3
        push_cast
        ring
    induction c with
    | zero => simpa using h1 d
    | succ n ih =>
      have := hU _ _ _ ih
      rw [smul_smul, ← mul_assoc, ← pow_succ'] at this
      convert this using 3 <;> push_cast <;> ring
  have hfwd (d : ℤ) (s : ℚ) (z : C.Gen →₀ UVRing) (hz : z ∈ C.piece d s) :
      e z ∈ piece (d, s) := by
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨g, m, n, rfl, rfl, rfl⟩ := hw
      exact (b.repr_symm_single g _).symm ▸ hmon g m n
    | zero => simp
    | add u w _ _ hu hw => exact (map_add e u w).symm ▸ add_mem hu hw
    | smul c u _ hu =>
      rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl
      · simp
      · rwa [one_smul]
  have hiff (d : ℤ) (s : ℚ) (z : C.Gen →₀ UVRing) : z ∈ C.piece d s ↔ e z ∈ piece (d, s) := by
    refine ⟨hfwd d s z, fun hz => ?_⟩
    obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (C.mem_iSup_piece z)
    have hz' : z = f (d, s) + ∑ p ∈ f.support.erase (d, s), f p := by
      rw [← hsum, Finsupp.sum]
      by_cases h : (d, s) ∈ f.support
      · exact (Finset.add_sum_erase _ _ h).symm
      · rw [Finset.erase_eq_of_notMem h, Finsupp.notMem_support_iff.1 h, zero_add]
    have h1 : e (∑ p ∈ f.support.erase (d, s), f p) ∈ ⨆ p ≠ (d, s), piece p := by
      rw [map_sum]
      exact sum_mem fun p hp => AddSubgroup.mem_iSup_of_mem p (AddSubgroup.mem_iSup_of_mem
        (Finset.ne_of_mem_erase hp) (hfwd p.1 p.2 _ (hf p)))
    have h2 : e (∑ p ∈ f.support.erase (d, s), f p) ∈ piece (d, s) := by
      rw [← sub_eq_of_eq_add' hz', map_sub]
      exact sub_mem hz (hfwd d s _ (hf (d, s)))
    have h3 := (hM.addSubgroup_iSupIndep (d, s)).le_bot ⟨h2, h1⟩
    rw [hz', (map_eq_zero_iff e e.injective).1 (AddSubgroup.mem_bot.1 h3), add_zero]
    exact hf (d, s)
  refine ⟨C, e, ⟨LinearMap.ext fun z => e.injective ?_, fun d s z hz => (hiff _ _ _).2 ?_⟩, he,
    hiff⟩
  · rw [LinearMap.comp_apply, he, he, LinearMap.zero_apply, map_zero]
    exact LinearMap.congr_fun hD (e z)
  · rw [he]
    exact hDp d s _ (hfwd d s z hz)

/-- **The hat homology is the homology of `C / (U, V)`.**  The differential of `C` induces one on
the quotient `Q` of `C` by its multiples of `U` and `V`, and the bidegrees of `C` induce pieces of
`Q`.  The hat homology in bidegree `(d, s)` is the group of cycles of this bidegree in `Q`, modulo
the boundaries of elements of bidegree `(d + 1, s)`. -/
theorem exists_hatHomology_equiv (C : BigradedUVComplex)
    {Q : Type} [AddCommGroup Q] [Module UVRing Q] (π : (C.Gen →₀ UVRing) →ₗ[UVRing] Q)
    (hπ : Function.Surjective π)
    (hker : LinearMap.ker π = Ideal.span {UVRing.U, UVRing.V} • ⊤) :
    ∃ D : Q →+ Q, (∀ v, D (π v) = π (C.differential v)) ∧
      ∀ (P : ℤ → ℚ → AddSubgroup Q), (∀ d s, (P d s : Set Q) = π '' C.piece d s) →
        ∀ d s, Nonempty (C.hatHomology d s ≃+
          ↥(D.ker ⊓ P d s) ⧸ ((P (d + 1) s).map D).addSubgroupOf (D.ker ⊓ P d s)) := by
  obtain ⟨e₀, he₀, hd₀, hp₀⟩ := C.exists_quotient_equiv
  let q : ((C.Gen →₀ UVRing) ⧸ (Ideal.span {UVRing.U, UVRing.V} • ⊤ :
      Submodule UVRing (C.Gen →₀ UVRing))) ≃ₗ[UVRing] Q :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (π.quotKerEquivOfSurjective hπ)
  have hq (v : C.Gen →₀ UVRing) : q (Submodule.Quotient.mk v) = π v := rfl
  let e : Q ≃+ (C.Gen →₀ ZMod 2) := q.symm.toAddEquiv.trans e₀
  have he (v : C.Gen →₀ UVRing) : e (π v) = e₀ (Submodule.Quotient.mk v) := by
    rw [← hq]
    exact congrArg e₀ (q.symm_apply_apply _)
  let D : Q →+ Q :=
    e.symm.toAddMonoidHom.comp (C.hatDifferential.toAddMonoidHom.comp e.toAddMonoidHom)
  have heD (x : Q) : e (D x) = C.hatDifferential (e x) := e.apply_symm_apply _
  refine ⟨D, fun v => e.injective ?_, fun P hP d s => ?_⟩
  · rw [heD, he, he, hd₀]
  have hPe (d : ℤ) (s : ℚ) (x : Q) : x ∈ P d s ↔ e x ∈ C.hatPiece d s := by
    rw [← SetLike.mem_coe, hP, ← SetLike.mem_coe, ← hp₀, Set.image_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, (he v).symm⟩
    · rintro ⟨v, hv, h⟩
      exact ⟨v, hv, e.injective ((he v).trans h)⟩
  have hA (x : Q) : x ∈ D.ker ⊓ P d s ↔ e x ∈ LinearMap.ker C.hatDifferential ⊓ C.hatPiece d s := by
    rw [AddSubgroup.mem_inf, Submodule.mem_inf, hPe, LinearMap.mem_ker, ← heD,
      EmbeddingLike.map_eq_zero_iff]
    rfl
  let g : ↥(D.ker ⊓ P d s) →+ C.hatHomology d s :=
    (Submodule.mkQ _).toAddMonoidHom.comp
      { toFun x := ⟨e x.1, (hA x.1).1 x.2⟩
        map_zero' := Subtype.ext (show e (0 : Q) = 0 from map_zero e)
        map_add' x y := Subtype.ext (map_add e x.1 y.1) }
  have hg : Function.Surjective g := fun y => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine ⟨⟨e.symm y, (hA _).2 (by rw [e.apply_symm_apply]; exact y.2)⟩, ?_⟩
    exact congrArg Submodule.Quotient.mk (Subtype.ext (e.apply_symm_apply _))
  have hgk : g.ker = ((P (d + 1) s).map D).addSubgroupOf (D.ker ⊓ P d s) := by
    ext x
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
    refine (Submodule.Quotient.mk_eq_zero _).trans ?_
    constructor
    · rintro ⟨w, hw, h⟩
      exact ⟨e.symm w, (hPe _ _ _).2 (by rwa [e.apply_symm_apply]), e.injective
        ((heD _).trans (by rw [e.apply_symm_apply]; exact h))⟩
    · rintro ⟨u, hu, h⟩
      exact ⟨e u, (hPe _ _ _).1 hu, (heD u).symm.trans (congrArg e h)⟩
  exact ⟨(QuotientAddGroup.quotientKerEquivOfSurjective g hg).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq hgk)⟩

end BorderedKnot.BigradedUVComplex
