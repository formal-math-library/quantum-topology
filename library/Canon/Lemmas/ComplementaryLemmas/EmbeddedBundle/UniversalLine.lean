import Canon.Geometry.Manifold.Instances.Grassmannian.Stable
import Canon.Lemmas.Analysis.OddCompactField.Borsuk

/-!
# The universal line bundle does not embed

The universal line bundle over `BO(1)`, the real projective space of infinite dimension, is no
subbundle of a trivial bundle of finite rank: a map to `ℝ^ι` that is linear and injective on its
fibres would restrict to odd maps of spheres of all dimensions without zeros, against the theorem of
Borsuk and Ulam.
-/

open Bundle Metric Module Set Topology

noncomputable section

namespace ComplementaryLemmas.GaussMap

/-- A continuous map from the universal line bundle over `BO(1)` to some `ℝ^ι` that is linear on the
fibres is zero on one of them. -/
theorem exists_not_injective_universalLine {F ι : Type*} [Fintype ι]
    (φ : ∀ x, BO.universalBundle 1 x →ₗ[ℝ] ι → ℝ)
    (hc : Continuous fun v : TotalSpace F (BO.universalBundle 1) => φ v.proj v.snd) :
    ∃ x, ¬ Function.Injective (φ x) := by
  by_contra! hφ
  let N := Fintype.card ι + 1
  let j : (Fin N → ℝ) →ₗ[ℝ] RealInfinity := RealInfty.incl N
  have hj : Continuous j := j.continuous_of_finiteDimensional
  have hj0 (x : Fin N → ℝ) (hx : x ≠ 0) : j x ≠ 0 := fun h => hx <| by
    refine (map_eq_zero_iff (RealInfty.extendByZero N) ?_).1 h
    exact (Finsupp.mapDomain_injective Fin.val_injective).comp (LinearEquiv.injective _)
  let U := {x : Fin N → ℝ // x ≠ 0}
  let frame (x : U) : StiefelManifold ℝ RealInfinity 1 :=
    ⟨fun _ => j x, linearIndependent_unique_iff.2 (hj0 x x.2)⟩
  let point (x : U) : TotalSpace F (BO.universalBundle 1) :=
    ⟨StiefelManifold.span (frame x), ⟨j x, Submodule.subset_span ⟨0, rfl⟩⟩⟩
  have hframe : Continuous frame :=
    (continuous_pi fun _ => hj.comp continuous_subtype_val).subtype_mk _
  have hspan : Continuous (StiefelManifold.span (K := ℝ) (V := RealInfinity) (n := 1)) :=
    continuous_coinduced_rng
  have hpoint : Continuous point :=
    continuous_induced_rng.2 ((hspan.comp hframe).prodMk (hj.comp continuous_subtype_val))
  have hodd (x y : U) (h : y.1 = -x.1) : φ _ (point y).snd = -φ _ (point x).snd := by
    have hs : StiefelManifold.span (frame y) = StiefelManifold.span (frame x) := Subtype.ext <| by
      change Submodule.span ℝ (range fun _ => j y) = Submodule.span ℝ (range fun _ => j x)
      rw [h, map_neg, range_const, range_const, ← Submodule.span_neg, neg_singleton, neg_neg]
    have key : ∀ (L M : BO 1) (_ : L = M) (v : L.1) (w : M.1), (v : RealInfinity) = -w →
        φ L v = -φ M w := by
      rintro L _ rfl v w hvw
      rw [← map_neg]
      exact congrArg (φ L) (Subtype.ext hvw)
    exact key _ _ hs _ _ (by change j y = -j x; rw [h, map_neg])
  classical
  let f (x : Fin N → ℝ) : ι → ℝ := if hx : x ≠ 0 then φ _ (point ⟨x, hx⟩).snd else 0
  have hf (x : U) : f x = φ _ (point x).snd := dif_pos x.2
  have hne {x : Fin N → ℝ} (hx : x ∈ sphere (0 : Fin N → ℝ) 1) : x ≠ 0 :=
    ne_zero_of_mem_unit_sphere ⟨x, hx⟩
  have hfc : ContinuousOn f (sphere 0 1) := continuousOn_iff_continuous_domRestrict.2 <|
    (hc.comp (hpoint.comp (continuous_subtype_val.subtype_mk fun x => hne x.2))).congr
      fun x => (hf ⟨x, hne x.2⟩).symm
  obtain ⟨x, hx, hx0⟩ := OddCompactField.exists_eq_zero_sphere (E := Fin N → ℝ) (F := ι → ℝ)
    (by rw [finrank_fintype_fun_eq_card, finrank_fin_fun]; exact Nat.lt_succ_self _) one_pos hfc
    fun x hx => (hf ⟨-x, neg_ne_zero.2 (hne hx)⟩).trans
      ((hodd ⟨x, hne hx⟩ _ rfl).trans (congrArg Neg.neg (hf ⟨x, hne hx⟩).symm))
  have hx' := hne (mem_sphere_zero_iff_norm.2 hx)
  rw [hf ⟨x, hx'⟩] at hx0
  exact hj0 x hx' (congrArg Subtype.val (hφ _ (hx0.trans (map_zero _).symm)))

end ComplementaryLemmas.GaussMap
