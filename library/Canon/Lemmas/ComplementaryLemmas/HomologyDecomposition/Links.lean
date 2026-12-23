import Canon.AlgebraicTopology.SingularHomology.Basic
import Canon.Lemmas.ComplementaryLemmas.HomologyDecomposition.Cells
import Canon.Lemmas.ComplementaryLemmas.HomologyDecomposition.Stages
import Canon.Lemmas.SingularHomology.Rank
import Canon.Lemmas.Topology.CWComplex.Homeomorph

/-!
# The attaching maps of a sequence of cones

The cones of `ComplementaryLemmas.ConeSequence` are attached by constant maps at a vertex. These maps are
cellular, and they induce zero on homology in positive degrees.

## Main definitions

* `ComplementaryLemmas.ConeSequence.stageZeroEquiv`: the part without cones is the space `B`.
* `ComplementaryLemmas.ConeSequence.Link p d k`: the pointed space `(L, p)` for `k = d`, and its point for
  every other `k`.
-/

noncomputable section

open Set Topology unitInterval

namespace ComplementaryLemmas.ConeSequence

section Attach

variable {B : Type} [TopologicalSpace B] (b : B) (M : ℕ → Type) [∀ k, TopologicalSpace (M k)]

/-- The part without cones is the space `B`. -/
def stageZeroEquiv : B ≃ₜ stageSet b M 0 where
  toFun x := ⟨base b M x, base_mem_stageSet 0 x⟩
  invFun z := retraction z.1
  left_inv _ := rfl
  right_inv := by
    rintro ⟨z, hz⟩
    obtain ⟨x, rfl⟩ | ⟨j, hj, -⟩ := cases_of_mem_stageSet hz
    exacts [rfl, absurd hj j.not_lt_zero]
  continuous_toFun := (base b M).continuous.subtype_mk _
  continuous_invFun := retraction.continuous.comp continuous_subtype_val

theorem singularHomology_map_attach (k : ℕ) :
    (TopCat.singularHomology ℤ (k + 1)).map (TopCat.ofHom (attach b M k)) = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun c =>
    AlgebraicTopology.singularHomologyFunctor_map_eq_zero_of_const _ k.succ_ne_zero _
      ⟨_, fun _ => rfl⟩ c)

theorem isCellular_attach [CWSpace B] [∀ k, CWSpace (M k)] [∀ k, Nonempty (M k)] [IsVertex b]
    (k m : ℕ) : MapsTo (fun x => (attach b M k x : Total b M))
      (RelCWComplex.skeletonLT (univ : Set (M k)) m)
      (RelCWComplex.skeletonLT (univ : Set (Total b M)) m) := fun x hx => by
  refine base_mem_skeletonLT ?_
  rintro rfl
  rw [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty] at hx
  exact hx

end Attach

section Link

variable {L : Type} (p : L) (d : ℕ)

/-- The space `L` for `k = d`, and its point `p` for every other `k`. -/
abbrev Link (k : ℕ) : Type := {x : L // k ≠ d → x = p}

instance (k : ℕ) : Nonempty (Link p d k) := ⟨⟨p, fun _ => rfl⟩⟩

variable {p d} {k : ℕ}

theorem subsingleton_link (h : k ≠ d) : Subsingleton (Link p d k) :=
  ⟨fun x y => Subtype.ext ((x.2 h).trans (y.2 h).symm)⟩

variable [TopologicalSpace L]

/-- The link with the index `d` is the space `L`. -/
def linkEquiv (h : k = d) : Link p d k ≃ₜ L :=
  (Homeomorph.setCongr (eq_univ_of_forall fun _ hk => absurd h hk)).trans (Homeomorph.Set.univ L)

instance [CWSpace L] : CWSpace (Link p d k) where
  toCWComplex := Classical.choice (by
    by_cases h : k = d
    · exact nonempty_cwComplex_of_homeomorph ⟨CWSpace.toCWComplex⟩ (linkEquiv h).symm
    · have := subsingleton_link (p := p) h
      exact ⟨inferInstance⟩)

end Link

end ComplementaryLemmas.ConeSequence

end
