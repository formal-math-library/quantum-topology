/-
Lifts of homeomorphisms to a covering by a lattice.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Wrapping

/-!
# Lifts of piecewise-linear homeomorphisms

Let a simply connected piecewise-linear manifold `P` be invariant under a lattice.  A homeomorphism
of the quotient that is the identity on the image of a connected invariant set `A` is covered by a
homeomorphism of `P` that is the identity on `A` and commutes with the translations.

* `KirbySiebenmann.IsWrapping.exists_lift`: the lift.
* `KirbySiebenmann.exists_extension`: extension by the identity to a larger set.
-/

open Function Set Topology PLBlob

namespace KirbySiebenmann

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {w : E → F} {L : AddSubgroup E} {P : Set E} {k : ℕ}

/-- A piecewise-linear manifold is locally path connected. -/
theorem locallyPathConnectedSpace (h : ∀ x ∈ P, IsLocallyCube k P x) :
    LocallyPathConnectedSpace P where
  path_connected_basis x := by
    refine ⟨fun N => ⟨fun hN => ?_, fun ⟨M, hM, h⟩ => Filter.mem_of_superset hM.1 h⟩⟩
    obtain ⟨B, hB, hBx, ⟨e⟩⟩ := (h x x.2).exists_subset x.2
      (mem_nhds_subtype_iff_nhdsWithin.1 hN)
    have hBP : B ⊆ P := fun y hy => (hB hy).1
    have : PathConnectedSpace (cube k) := isPathConnected_iff_pathConnectedSpace.1
      ((convex_Icc 0 1).isPathConnected ⟨0, left_mem_Icc.2 zero_le_one⟩)
    have hr : range (inclusion hBP ∘ e.symm) = Subtype.val ⁻¹' B := by
      rw [(EquivLike.surjective e.symm).range_comp, range_inclusion]
      rfl
    refine ⟨Subtype.val ⁻¹' B, ⟨preimage_coe_mem_nhds_subtype.2 hBx, hr ▸ isPathConnected_range
      ((continuous_inclusion hBP).comp e.symm.isPL.continuous)⟩, fun y hy => ?_⟩
    obtain ⟨z, hz, h⟩ := (hB hy).2
    exact Subtype.ext h ▸ hz

/-- **Lifting.**  Let the homeomorphism `g` of the quotient of `P` be the identity on the image of
the connected invariant set `A`.  Then it is covered by a homeomorphism of `P` that is the identity
on `A` and commutes with the translations of the lattice. -/
theorem IsWrapping.exists_lift [FiniteDimensional ℝ F] (hw : IsWrapping w L) (hP : IsCocompact L P)
    (h : ∀ x ∈ P, IsLocallyCube k P x) [SimplyConnectedSpace P] (g : PLHomeo (w '' P) (w '' P))
    {A : Set P} (hA : IsPreconnected A) (hne : A.Nonempty)
    (hAL : ∀ x ∈ A, ∀ y : P, (y : E) - x ∈ L → y ∈ A)
    (hg : ∀ x ∈ A, g (imageFactorization w P x) = imageFactorization w P x) :
    ∃ φ : PLHomeo P P, (∀ x, imageFactorization w P (φ x) = g (imageFactorization w P x)) ∧
      (∀ x ∈ A, φ x = x) ∧ ∀ x y : P, (x : E) - y ∈ L → (φ x : E) - φ y = x - y := by
  have := locallyPathConnectedSpace h
  have hc := hw.isCoveringMap hP
  obtain ⟨a, ha⟩ := hne
  have key (g : PLHomeo (w '' P) (w '' P))
      (hg : ∀ x ∈ A, g (imageFactorization w P x) = imageFactorization w P x) :
      ∃ f : P → P, IsPL f ∧ (∀ x, imageFactorization w P (f x) = g (imageFactorization w P x)) ∧
        ∀ x ∈ A, f x = x := by
    have hgq := g.isPL.comp (hw.isPL P)
    obtain ⟨f, ⟨hfa, hf⟩, -⟩ := hc.existsUnique_continuousMap_lifts ⟨_, hgq.continuous⟩ a a
      (hg a ha).symm
    refine ⟨f, hw.isPL_of_isPL_comp hP h f.continuous (hf ▸ hgq), congrFun hf, fun x hx => ?_⟩
    exact hc.eqOn_of_comp_eqOn hA f.continuous.continuousOn continuousOn_id
      (fun y hy => (congrFun hf y).trans (hg y hy)) ha hfa hx
  obtain ⟨f, hf, hfg, hfA⟩ := key g hg
  obtain ⟨f', hf', hfg', hfA'⟩ := key g.symm fun x hx => by
    conv_lhs => rw [← hg x hx, g.symm_apply_apply]
  have hinv {f f' : P → P} {g : PLHomeo (w '' P) (w '' P)} (hf : IsPL f) (hf' : IsPL f')
      (hfg : ∀ x, imageFactorization w P (f x) = g (imageFactorization w P x))
      (hfg' : ∀ x, imageFactorization w P (f' x) = g.symm (imageFactorization w P x))
      (hfA : f a = a) (hfA' : f' a = a) : f' ∘ f = id :=
    hc.eq_of_comp_eq (hf'.continuous.comp hf.continuous) continuous_id (funext fun x => by
      simp [hfg', hfg]) a (by simp [hfA, hfA'])
  refine ⟨⟨⟨⟨f, f', congrFun (hinv hf hf' hfg hfg' (hfA a ha) (hfA' a ha)), congrFun
    (hinv hf' hf hfg' hfg (hfA' a ha) (hfA a ha))⟩, hf.continuous, hf'.continuous⟩, hf, hf'⟩, hfg,
    hfA, fun x y hxy => ?_⟩
  let t (z : P) : P := ⟨(x : E) - y + z, hP.add_mem _ hxy z z.2⟩
  have ht : Continuous t := (continuous_const.add continuous_subtype_val).subtype_mk _
  have hwt (z : P) : imageFactorization w P (t z) = imageFactorization w P z :=
    Subtype.ext ((hw.eq_iff _ _).2 (by simpa [t] using hxy))
  have h1 := congrFun (hc.eq_of_comp_eq (hf.continuous.comp ht) (ht.comp hf.continuous)
    (funext fun z => by simp [hfg, hwt]) a (by
      simp only [comp_apply, hfA a ha]
      exact hfA _ (hAL a ha _ (by simpa [t] using hxy)))) y
  have h2 : t y = x := Subtype.ext (sub_add_cancel _ _)
  rw [comp_apply, h2] at h1
  exact (congrArg (fun z : P => (z : E) - f y) h1).trans (add_sub_cancel_right _ _)

/-- **Extension by the identity.**  A homeomorphism of `P` extends to a larger set `W` by the
identity if it is the identity near the points of `W` that do not lie in the interior of `P`. -/
theorem exists_extension {W : Set E} (hPW : P ⊆ W) (φ : PLHomeo P P)
    (h : ∀ x ∈ W, P ∈ 𝓝[W] x ∨ {y | ∀ hy : y ∈ P, φ ⟨y, hy⟩ = ⟨y, hy⟩} ∈ 𝓝[W] x) :
    ∃ Φ : PLHomeo W W, (∀ x : P, Φ ⟨x, hPW x.2⟩ = ⟨φ x, hPW (φ x).2⟩) ∧
      ∀ x : W, (x : E) ∉ P → Φ x = x := by
  classical
  let e (φ : P → P) (x : W) : W := if hx : (x : E) ∈ P then ⟨φ ⟨x, hx⟩, hPW (φ ⟨x, hx⟩).2⟩ else x
  have he (φ : P → P) (x : P) : e φ ⟨x, hPW x.2⟩ = ⟨φ x, hPW (φ x).2⟩ := dif_pos x.2
  have he' (φ : P → P) {x : W} (hx : (x : E) ∉ P) : e φ x = x := dif_neg hx
  have hPL {φ : P → P} (hφ : IsPL φ)
      (h : ∀ x ∈ W, P ∈ 𝓝[W] x ∨ {y | ∀ hy : y ∈ P, φ ⟨y, hy⟩ = ⟨y, hy⟩} ∈ 𝓝[W] x) :
      IsPL (e φ) := by
    refine isPL_of_forall_nhdsWithin fun x => (h x x.2).elim (fun hx => ⟨P, hPW, hx, ?_⟩)
      fun hx => ⟨_, inter_subset_left, Filter.inter_mem self_mem_nhdsWithin hx, ?_⟩
    · exact (isPL_iff_val fun y => congrArg Subtype.val (he φ y).symm).1 hφ
    · refine (isPL_iff_val fun y => ?_).1 (isPL_inclusion (inter_subset_left (s := W)))
      by_cases hy : (y : E) ∈ P
      · exact ((congrArg Subtype.val (he φ ⟨y, hy⟩)).trans
          (congrArg (fun z : P => (z : E)) (y.2.2 hy))).symm
      · exact (congrArg Subtype.val (he' φ (x := ⟨y, y.2.1⟩) hy)).symm
  have hinv {φ ψ : P → P} (h : ∀ x, ψ (φ x) = x) (x : W) : e ψ (e φ x) = x := by
    by_cases hx : (x : E) ∈ P
    · rw [he φ ⟨x, hx⟩, he ψ (φ ⟨x, hx⟩)]
      exact Subtype.ext (congrArg (fun z : P => (z : E)) (h ⟨x, hx⟩))
    · rw [he' φ hx, he' ψ hx]
  have h1 := hPL φ.isPL h
  have h2 := hPL φ.symm.isPL fun x hx => (h x hx).imp_right fun h => Filter.mem_of_superset h
    fun y hy hyP => (congrArg φ.symm (hy hyP).symm).trans (φ.symm_apply_apply _)
  exact ⟨⟨⟨⟨e φ, e φ.symm, hinv φ.symm_apply_apply, hinv φ.apply_symm_apply⟩, h1.continuous,
    h2.continuous⟩, h1, h2⟩, he φ, fun x hx => he' φ hx⟩

end KirbySiebenmann
