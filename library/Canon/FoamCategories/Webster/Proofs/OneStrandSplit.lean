/-
The graded simple modules of a block with one red strand have only scalar endomorphisms.
-/
import Canon.Bridge.Proofs.KLR.ToOther
import Canon.Bridge.Proofs.Stendhal.Equiv
import Canon.FoamCategories.Webster.Proofs.RedOrder.OneOrigin
import Canon.GradedModule.Restriction
import Canon.Lemmas.FloerLinks.Webster.ClassScale
import Canon.Lemmas.GradedModule.SimpleQuotient
import Canon.Lemmas.KLR.Split

/-!
# One red strand is split

A block of `T^λ` with one red strand is a quotient of the quiver Hecke algebra, in every degree.
As the graded simple modules of the latter have only scalar endomorphisms, so have those of the
block, in units of `1 / D` as well.

## Main statements

* `FloerLinks.Webster.isSplit_of_surjective`: splitness passes to graded quotients.
* `FloerLinks.Webster.isSplit_oneRed`: the blocks with one red strand are split.
-/

noncomputable section

namespace FloerLinks.Webster

universe u v

open CategoryTheory GradedModuleCatB

section Surjective

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- A quotient of a split graded algebra by a map that keeps the degrees is split. -/
theorem isSplit_of_surjective (g : A →ₐ[k] B) (hg : ∀ n, ∀ a ∈ 𝒜 n, g a ∈ ℬ n)
    (hsurj : Function.Surjective g) (h : IsSplit k 𝒜) : IsSplit k ℬ := by
  intro L hL f
  let φ : A →ₙ+* B := g.toRingHom.toNonUnitalRingHom
  have hmem : ∀ x : L, x ∈ restrictCarrier φ L := fun x => by
    show g 1 • x = x
    rw [map_one, one_smul]
  let R := (restrict φ hg).obj L
  have hR : R.IsSimple := by
    refine ⟨?_, fun K hK => ?_⟩
    · obtain ⟨x, hx⟩ := hL.1
      exact ⟨⟨x, hmem x⟩, fun h0 => hx (congrArg Subtype.val h0)⟩
    let K' : Submodule B L :=
      { carrier := {x | (⟨x, hmem x⟩ : R) ∈ K}
        add_mem' := fun hx hy => K.add_mem hx hy
        zero_mem' := K.zero_mem
        smul_mem' := fun b x hx => by
          obtain ⟨a, rfl⟩ := hsurj b
          exact K.smul_mem a hx }
    have hK' : L.IsHomogeneous K' := by
      let val : R →+ L :=
        { toFun := fun x => x.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
      intro x hx
      have key : ∀ z : R, z ∈ AddSubgroup.closure {y : R | y ∈ K ∧ ∃ n, y ∈ R.deg n} →
          val z ∈ AddSubgroup.closure {y : L | y ∈ K' ∧ ∃ n, y ∈ L.deg n} := fun z hz => by
        induction hz using AddSubgroup.closure_induction with
        | mem y hy => exact AddSubgroup.subset_closure ⟨hy.1, hy.2⟩
        | zero => rw [map_zero]; exact zero_mem _
        | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
        | neg y _ hy => rw [map_neg]; exact neg_mem hy
      exact key _ (hK (⟨x, hmem x⟩ : R) hx)
    rcases hL.2 K' hK' with hK'' | hK''
    · exact .inl ((Submodule.eq_bot_iff _).2 fun x hx => Subtype.ext
        ((Submodule.mem_bot B).1 (hK'' ▸ (show x.1 ∈ K' from hx))))
    · exact .inr (eq_top_iff.2 fun x _ => show x.1 ∈ K' from hK'' ▸ Submodule.mem_top)
  obtain ⟨c, hc⟩ := h R hR ((restrict φ hg).map f)
  refine ⟨c, fun x => ?_⟩
  have h1 : f.1 x = g (algebraMap k A c) • x := congrArg Subtype.val (hc ⟨x, hmem x⟩)
  rwa [AlgHom.commutes] at h1

end Surjective

open Canon Canon.Stendhal
open RedOrder (originTriple fromKLR)

variable {I : Type u}

section Degrees

variable {D : Canon.CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  (lam : Fin 1 → I → ℕ) (μ : I →₀ ℕ)

/-- The map of the quiver Hecke algebra onto a block with one red strand keeps the degrees. -/
theorem fromKLR_mem_degreePiece {n : ℤ} {r : KLR.KLRAlgebra P μ}
    (hr : r ∈ KLR.degreePiece P μ n) :
    fromKLR P lam μ r ∈ TensorProductAlgebra.degreePiece P lam μ n := by
  refine KLR.map_mem_of_generators P (TensorProductAlgebra.degreePiece P lam μ)
    (fun _ _ _ _ hy hz => SetLike.GradedMul.mul_mem hy hz)
    (fromKLR P lam μ).toNonUnitalAlgHom ?_ (fun s => ?_) (fun a s => ?_) (fun a s => ?_) hr
  · show fromKLR P lam μ 1 ∈ _
    rw [map_one]
    exact SetLike.GradedOne.one_mem
  · show fromKLR P lam μ _ ∈ _
    rw [fromKLR, KLR.e, KLR.lift_mk]
    exact TensorProductAlgebra.e_mem_degreePiece P lam _
  · show fromKLR P lam μ _ ∈ _
    rw [map_mul, fromKLR, KLR.e, KLR.x, KLR.lift_mk, KLR.lift_mk]
    have hd : Stendhal.dotDegree D (originTriple s).1 (a + 1) = KLR.dotDegree D s.1 a := by
      show Stendhal.dotDegree D (none :: s.1.map some) (a + 1) = _
      rw [Stendhal.dotDegree, KLR.dotDegree, List.getElem?_cons_succ, List.getElem?_map]
      rcases s.1[a]? with _ | i <;> rfl
    exact ⟨_, Submodule.subset_span (hd ▸ Stendhal.HasDegree.x (a + 1) (originTriple s)),
      map_mul (TensorProductAlgebra.ofStendhal P lam μ) _ _⟩
  · show fromKLR P lam μ _ ∈ _
    rw [map_mul, fromKLR, KLR.e, KLR.tau, KLR.lift_mk, KLR.lift_mk]
    have hd : Stendhal.crossingDegree D lam (originTriple s).1 (a + 1) =
        KLR.crossingDegree D s.1 a := by
      show Stendhal.crossingDegree D lam (none :: s.1.map some) (a + 1) = _
      rw [Stendhal.crossingDegree, KLR.crossingDegree, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_map, List.getElem?_map]
      rcases s.1[a]? with _ | i <;> rcases s.1[a + 1]? with _ | j <;> rfl
    exact ⟨_, Submodule.subset_span (hd ▸ Stendhal.HasDegree.tau (a + 1) (originTriple s)),
      map_mul (TensorProductAlgebra.ofStendhal P lam μ) _ _⟩

/-- The map of the quiver Hecke algebra onto a block with one red strand is onto. -/
theorem fromKLR_surjective : Function.Surjective (fromKLR P lam μ) := fun z => by
  obtain ⟨r, hr⟩ := (RedOrder.originEquiv P lam μ).surjective z
  obtain ⟨r, rfl⟩ := RingQuot.mkAlgHom_surjective k (RedOrder.firstDotRel P lam μ) r
  exact ⟨r, (RedOrder.fromCyclotomicAlg_apply r).symm.trans hr⟩

end Degrees

section OneRed

open _root_.KLR.CupCap (form symmetrizer)

variable {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [hQ : Fact (_root_.KLR.IsParameterPolynomials C Q)]
  {D : ℕ} [NeZero D] (lam : Fin 1 → I → ℕ) (ν : Multiset I)

/-- **A block with one red strand is split**: its graded simple modules have only scalar
endomorphisms. -/
theorem isSplit_oneRed : GradedModuleCatB.IsSplit k
    (_root_.KLR.TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q lam ν) := by
  classical
  have hν := Multiset.toFinsupp_toMultiset ν
  let g : _root_.KLRAlgebra Q ν →ₐ[k] _root_.KLR.TensorProductAlgebra Q lam ν :=
    (_root_.KLR.TensorProductAlgebra.otherEquiv hQ.out lam hν).symm.toAlgHom.comp
      ((fromKLR hQ.out.toOther lam _).comp
        (_root_.KLRAlgebra.otherEquiv hν hQ.out).toAlgHom)
  have hg : ∀ n, ∀ a ∈ _root_.KLRAlgebra.grading C.pairing Q ν n,
      g a ∈ _root_.KLR.TensorProductAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν n :=
    fun n a ha => _root_.KLR.TensorProductAlgebra.otherEquiv_symm_mem_grading hQ.out hν
      (fromKLR_mem_degreePiece _ lam _ (_root_.KLRAlgebra.otherEquiv_mem_degreePiece hν hQ.out ha))
  have hgen : ∀ g : _root_.KLRAlgebra.Gen ν, _root_.KLRAlgebra.genDegree (form C D) g =
      D * _root_.KLRAlgebra.genDegree C.pairing g := fun g => by
    rcases g with g | g | g <;>
      simp [_root_.KLRAlgebra.genDegree, form]
  have hscaled : ∀ n, ∀ a ∈ _root_.KLRAlgebra.grading (form C D) Q ν n,
      g a ∈ _root_.KLR.TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q lam ν n := by
    intro n a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨w, rfl, rfl⟩ := ha
      have hsum : (w.map (_root_.KLRAlgebra.genDegree (form C D))).sum =
          D * (w.map (_root_.KLRAlgebra.genDegree C.pairing)).sum := by
        rw [← List.sum_map_mul_left]
        exact congrArg List.sum (List.map_congr_left fun g _ => hgen g)
      rw [hsum, show _root_.KLR.TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q lam ν
        ((D : ℤ) * (w.map (_root_.KLRAlgebra.genDegree C.pairing)).sum) = _ from grading_mul _]
      exact hg _ _ (Submodule.subset_span ⟨w, rfl, rfl⟩)
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  refine isSplit_of_surjective g hscaled ?_ (_root_.KLRAlgebra.isSplit (form C D) Q
    (fun i j => ?_) (fun i => ?_) ν)
  · exact ((_root_.KLR.TensorProductAlgebra.otherEquiv hQ.out lam hν).symm.surjective.comp
      (fromKLR_surjective _ lam _)).comp (_root_.KLRAlgebra.otherEquiv hν hQ.out).surjective
  · rw [form, form]
    simp only [QuantumGroup.CartanDatum.pairing, C.symm i j]
  · simp only [form, QuantumGroup.CartanDatum.pairing, C.cartan_diag]
    have := C.d_pos i
    have := NeZero.pos D
    positivity

end OneRed

end FloerLinks.Webster

end
