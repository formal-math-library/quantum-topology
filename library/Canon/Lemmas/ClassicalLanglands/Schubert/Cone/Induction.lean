/-
Pure dimension of strata cut out by single equations.
-/
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.NoetherianSpace

/-!
# The dimension induction for a stratified space

Let an irreducible closed set `Y` of a Noetherian space be the disjoint union of finitely many
strata with depths, the boundary of each stratum lying in deeper strata, and suppose that the
boundary of each stratum is cut out by one equation, in the sense that it takes at most one from
the dimension of an irreducible closed subset of the closure that meets the stratum.  Then the
closure of a stratum of depth `h` has pure dimension `dim Y - h`.  The argument is that of
Mirković and Vilonen for their cycles: an induction down from `Y` for the lower bound and up
from the deepest strata for the upper bound.

## Main results

* `ClassicalLanglands.Schubert.Stratification.dim_add_depth_eq`: the components of the closure
  of a stratum have dimension `dim Y - h`.
* `ClassicalLanglands.Schubert.Stratification.topologicalKrullDim_component`: so do the
  components of the stratum.
-/

open TopologicalSpace Set

namespace ClassicalLanglands.Schubert

variable {X : Type*} [TopologicalSpace X]

/-- A maximal irreducible closed subset of a closed set in a Noetherian space meets every subset
whose closure is that set. -/
theorem inter_nonempty_of_maximal [NoetherianSpace X] {S C : Set X}
    (hC : Maximal (fun C => IsClosed C ∧ IsIrreducible C ∧ C ⊆ closure S) C) :
    (C ∩ S).Nonempty := by
  classical
  obtain ⟨F, hFfin, hFc, hFi, hF⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (isClosed_closure (s := S))
  by_contra hempty
  have hmem : ∀ E ∈ F, E ⊆ closure S := fun E hE => hF ▸ subset_sUnion_of_mem hE
  have hSR : S ⊆ ⋃₀ (F \ {C}) := fun x hx => by
    have h1 : x ∈ ⋃₀ F := hF ▸ subset_closure hx
    obtain ⟨E, hE, hxE⟩ := h1
    exact ⟨E, ⟨hE, fun hEC => hempty ⟨x, (mem_singleton_iff.1 hEC) ▸ hxE, hx⟩⟩, hxE⟩
  have hR : IsClosed (⋃₀ (F \ {C})) := by
    rw [sUnion_eq_biUnion]
    exact (hFfin.sdiff).isClosed_biUnion fun E hE => hFc E hE.1
  have hCR : C ⊆ ⋃₀ (F \ {C}) := hC.prop.2.2.trans (closure_minimal hSR hR)
  obtain ⟨E, hE, hCE⟩ := isIrreducible_iff_sUnion_isClosed.1 hC.prop.2.1
    (hFfin.sdiff (t := {C})).toFinset (fun E hE => hFc E ((Finite.mem_toFinset _).1 hE).1)
    (by simpa using hCR)
  obtain ⟨hEF, hEC⟩ := (Finite.mem_toFinset _).1 hE
  exact hEC (mem_singleton_iff.2
    (hC.eq_of_le ⟨hFc E hEF, hFi E hEF, hmem E hEF⟩ hCE).symm)

/-- The closure of a component of a subset is a maximal irreducible closed subset of the closure,
and gives the component back on intersecting. -/
theorem maximal_closure_component {S : Set X} (hS : IsLocallyClosed S) {C : Set S}
    (hC : C ∈ irreducibleComponents S) :
    Maximal (fun D => IsClosed D ∧ IsIrreducible D ∧ D ⊆ closure S) (closure (Subtype.val '' C)) ∧
      Subtype.val '' C = closure (Subtype.val '' C) ∩ S := by
  have hcl := isClosed_of_mem_irreducibleComponents C hC
  have hirr : IsIrreducible (Subtype.val '' C) :=
    hC.1.image _ continuous_subtype_val.continuousOn
  have himg : Subtype.val '' C = closure (Subtype.val '' C) ∩ S := by
    refine Set.Subset.antisymm (fun x hx => ⟨subset_closure hx, ?_⟩) fun x hxx => ?_
    · obtain ⟨y, -, rfl⟩ := hx
      exact y.2
    · obtain ⟨hx, hxS⟩ := hxx
      have : (⟨x, hxS⟩ : S) ∈ closure C := closure_subtype.2 hx
      rw [hcl.closure_eq] at this
      exact ⟨_, this, rfl⟩
  refine ⟨⟨⟨isClosed_closure, hirr.closure, closure_mono (Subtype.coe_image_subset S C)⟩,
    fun D ⟨hDc, hDi, hDS⟩ hle => ?_⟩, himg⟩
  obtain ⟨U, Z, hU, hZ, hSUZ⟩ := hS
  obtain ⟨x, hx⟩ := hirr.nonempty
  have hxS : x ∈ S := (himg.subset hx).2
  have hxU : x ∈ U := (hSUZ.subset hxS).1
  have hDUS : D ∩ U ⊆ S := fun z ⟨hzD, hzU⟩ =>
    hSUZ.superset ⟨hzU, closure_minimal (hSUZ.subset.trans inter_subset_right) hZ (hDS hzD)⟩
  -- the trace of `D` on the open set is irreducible in `S` and contains the component's trace
  have hne : (D ∩ U).Nonempty := ⟨x, hle (subset_closure hx), hxU⟩
  have hpre : IsIrreducible ((Subtype.val ⁻¹' D) : Set S) := by
    refine ⟨⟨⟨x, hxS⟩, hle (subset_closure hx)⟩, fun u v hu hv => ?_⟩
    obtain ⟨u', hu', rfl⟩ := isOpen_induced_iff.1 hu
    obtain ⟨v', hv', rfl⟩ := isOpen_induced_iff.1 hv
    rintro ⟨a, haD, hau⟩ ⟨b, hbD, hbv⟩
    have haS := hSUZ.subset a.2
    have hbS := hSUZ.subset b.2
    obtain ⟨z, hzD, hz⟩ := hDi.2 (u' ∩ U) (v' ∩ U) (hu'.inter hU) (hv'.inter hU)
      ⟨a, haD, hau, haS.1⟩ ⟨b, hbD, hbv, hbS.1⟩
    exact ⟨⟨z, hDUS ⟨hzD, hz.1.2⟩⟩, hzD, hz.1.1, hz.2.1⟩
  have hpc : (Subtype.val ⁻¹' D : Set S) ⊆ C := hC.2 hpre fun y hy =>
    hle (subset_closure ⟨y, hy, rfl⟩)
  calc D ⊆ closure (D ∩ U) := subset_closure_inter_of_isPreirreducible_of_isOpen hDi.2 hU hne
    _ ⊆ closure (Subtype.val '' C) := closure_mono fun z hz =>
      ⟨⟨z, hDUS hz⟩, hpc hz.1, rfl⟩

/-- A closed irreducible set, cut into finitely many strata with depths, each stratum having its
boundary in deeper strata and cut out by one equation. -/
structure Stratification (X : Type*) [TopologicalSpace X] (J : Type*) where
  /-- The strata. -/
  stratum : J → Set X
  /-- The depth of a stratum. -/
  depth : J → ℕ
  /-- The dimension of irreducible closed sets. -/
  dim : Set X → ℕ
  pairwise_disjoint : Pairwise fun a b => Disjoint (stratum a) (stratum b)
  isClosed_iUnion : IsClosed (⋃ a, stratum a)
  isIrreducible_iUnion : IsIrreducible (⋃ a, stratum a)
  depth_le : ∀ a, depth a ≤ dim (⋃ a, stratum a)
  closure_diff_subset : ∀ a, closure (stratum a) \ stratum a ⊆
    ⋃ (b) (_ : depth a < depth b), stratum b
  not_subset_stratum : ∀ a C, IsClosed C → IsIrreducible C → C ⊆ closure (stratum a) → 0 < dim C →
    ¬ C ⊆ stratum a
  cut : ∀ a C D, IsClosed C → IsIrreducible C → C ⊆ closure (stratum a) →
    (C ∩ stratum a).Nonempty → IsClosed D → IsIrreducible D → D ⊆ C \ stratum a →
    ∃ E, IsClosed E ∧ IsIrreducible E ∧ D ⊆ E ∧ E ⊆ C \ stratum a ∧ dim C ≤ dim E + 1

namespace Stratification

variable {J : Type*} (P : Stratification X J)

/-- The union of the strata of depth at least `j`. -/
def deep (j : ℕ) : Set X := ⋃ (b) (_ : j ≤ P.depth b), P.stratum b

/-- The closure of a stratum lies in the stratum and the deeper ones. -/
theorem closure_subset (a : J) :
    closure (P.stratum a) ⊆ P.stratum a ∪ P.deep (P.depth a + 1) := fun x hx => by
  by_cases hxa : x ∈ P.stratum a
  · exact Or.inl hxa
  · simpa [deep, Nat.add_one_le_iff] using Or.inr (a := x ∈ P.stratum a)
      (P.closure_diff_subset a ⟨hx, hxa⟩)

variable [Finite J]

/-- The union of the deep strata is closed. -/
theorem isClosed_deep (j : ℕ) : IsClosed (P.deep j) := by
  have h : P.deep j = ⋃ (b) (_ : j ≤ P.depth b), closure (P.stratum b) := by
    refine Set.Subset.antisymm (iUnion₂_mono fun b _ => subset_closure)
        (iUnion₂_subset fun b hb => ?_)
    refine (P.closure_subset b).trans (union_subset (subset_iUnion₂_of_subset b hb subset_rfl) ?_)
    exact iUnion₂_subset fun c hc => subset_iUnion₂_of_subset c (by omega) subset_rfl
  rw [h]
  exact isClosed_iUnion_of_finite fun b => isClosed_iUnion_of_finite fun _ => isClosed_closure

omit [Finite J] in
/-- A stratum misses the deeper ones. -/
theorem disjoint_deep (a : J) : Disjoint (P.stratum a) (P.deep (P.depth a + 1)) := by
  simp only [deep, disjoint_iUnion_right]
  exact fun b hb => P.pairwise_disjoint fun h => by subst h; omega

/-- An irreducible closed set in the union of the strata of depth at least `j` lies in the deeper
ones or in the closure of a stratum of depth `j`. -/
theorem subset_deep_or_closure {j : ℕ} {D : Set X} (hD : IsIrreducible D) (h : D ⊆ P.deep j) :
    D ⊆ P.deep (j + 1) ∨ ∃ a, P.depth a = j ∧ D ⊆ closure (P.stratum a) := by
  classical
  have := Fintype.ofFinite J
  let F : Finset (Set X) := insert (P.deep (j + 1))
    ((Finset.univ.filter fun a => P.depth a = j).image fun a => closure (P.stratum a))
  obtain ⟨Z, hZ, hDZ⟩ := isIrreducible_iff_sUnion_isClosed.1 hD F (by
    simp only [F, Finset.mem_insert, Finset.mem_image]
    rintro Z (rfl | ⟨a, -, rfl⟩)
    · exact P.isClosed_deep _
    · exact isClosed_closure) fun x hx => by
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 (h hx)
    rcases eq_or_lt_of_le hb with hb | hb
    · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_image.2
        ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb.symm⟩, rfl⟩), subset_closure hxb⟩
    · exact ⟨_, Finset.mem_insert_self _ _, mem_iUnion₂.2 ⟨b, hb, hxb⟩⟩
  rcases Finset.mem_insert.1 hZ with rfl | hZ
  · exact Or.inl hDZ
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hZ
    exact Or.inr ⟨a, (Finset.mem_filter.1 ha).2, hDZ⟩

/-- Lower bound: an irreducible closed set in the strata of depth at least `j` lies in one of
dimension at least `dim Y - j` in those strata. -/
theorem exists_superset_le_dim (j : ℕ) {D : Set X} (hDc : IsClosed D) (hDi : IsIrreducible D)
    (hD : D ⊆ P.deep j) :
    ∃ E, IsClosed E ∧ IsIrreducible E ∧ D ⊆ E ∧ E ⊆ P.deep j ∧
      P.dim (⋃ a, P.stratum a) ≤ P.dim E + j := by
  induction j generalizing D with
  | zero =>
    exact ⟨_, P.isClosed_iUnion, P.isIrreducible_iUnion,
      hD.trans (iUnion₂_subset fun b _ => subset_iUnion P.stratum b),
      iUnion_subset fun b => subset_iUnion₂_of_subset b (Nat.zero_le _) subset_rfl, le_rfl⟩
  | succ j ih =>
    obtain ⟨E, hEc, hEi, hDE, hEj, hdim⟩ := ih hDc hDi (hD.trans (iUnion₂_subset fun b hb =>
      subset_iUnion₂_of_subset b (by omega) subset_rfl))
    by_cases hEsub : E ⊆ P.deep (j + 1)
    · exact ⟨E, hEc, hEi, hDE, hEsub, by omega⟩
    obtain ⟨a, ha, hEa⟩ := (P.subset_deep_or_closure hEi hEj).resolve_left hEsub
    subst ha
    have hmeet : (E ∩ P.stratum a).Nonempty := by
      obtain ⟨x, hx, hxd⟩ := not_subset.1 hEsub
      exact ⟨x, hx, (P.closure_subset a (hEa hx)).resolve_right hxd⟩
    obtain ⟨E', hE'c, hE'i, hDE', hE', hdim'⟩ := P.cut a E D hEc hEi hEa hmeet hDc hDi
      fun x hx => ⟨hDE hx, fun hxa => disjoint_left.1 (P.disjoint_deep a) hxa (hD hx)⟩
    exact ⟨E', hE'c, hE'i, hDE', fun x hx =>
      (P.closure_subset a (hEa (hE' hx).1)).resolve_left (hE' hx).2, by omega⟩

/-- Upper bound: irreducible closed subsets of the closure of a stratum of depth `h` have
dimension at most `dim Y - h`. -/
theorem dim_add_depth_le (a : J) {C : Set X} (hCc : IsClosed C) (hCi : IsIrreducible C)
    (hC : C ⊆ closure (P.stratum a)) : P.dim C + P.depth a ≤ P.dim (⋃ a, P.stratum a) := by
  induction hm : P.dim (⋃ a, P.stratum a) - P.depth a using Nat.strongRecOn generalizing a C with
  | ind m ih =>
    subst hm
    have deeper : ∀ D, IsClosed D → IsIrreducible D → D ⊆ P.deep (P.depth a + 1) →
        P.dim D + (P.depth a + 1) ≤ P.dim (⋃ a, P.stratum a) := by
      intro D hDc hDi hD
      classical
      have := Fintype.ofFinite J
      let F : Finset (Set X) := (Finset.univ.filter fun b => P.depth a < P.depth b).image
        fun b => closure (P.stratum b)
      obtain ⟨Z, hZ, hDZ⟩ := isIrreducible_iff_sUnion_isClosed.1 hDi F (by
        simp only [F, Finset.mem_image]
        rintro Z ⟨b, -, rfl⟩
        exact isClosed_closure) fun x hx => by
        obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 (hD hx)
        exact ⟨_, Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩, rfl⟩,
          subset_closure hxb⟩
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hZ
      have hab := (Finset.mem_filter.1 hb).2
      have := P.depth_le b
      have := ih _ (by omega) b hDc hDi hDZ rfl
      omega
    by_cases hdeep : C ⊆ P.deep (P.depth a + 1)
    · have := deeper C hCc hCi hdeep
      omega
    have hmeet : (C ∩ P.stratum a).Nonempty := by
      obtain ⟨x, hx, hxd⟩ := not_subset.1 hdeep
      exact ⟨x, hx, (P.closure_subset a (hC hx)).resolve_right hxd⟩
    rcases Nat.eq_zero_or_pos (P.dim C) with h0 | hpos
    · have := P.depth_le a
      omega
    obtain ⟨x, hx, hxa⟩ := not_subset.1 (P.not_subset_stratum a C hCc hCi hC hpos)
    have hxd : x ∈ C ∩ P.deep (P.depth a + 1) :=
      ⟨hx, (P.closure_subset a (hC hx)).resolve_left hxa⟩
    have hsub : closure {x} ⊆ C \ P.stratum a := by
      refine (closure_minimal (singleton_subset_iff.2 hxd) (hCc.inter (P.isClosed_deep _))).trans ?_
      exact fun z hz => ⟨hz.1, fun hza => disjoint_left.1 (P.disjoint_deep a) hza hz.2⟩
    obtain ⟨E, hEc, hEi, -, hE, hdim⟩ := P.cut a C (closure {x}) hCc hCi hC hmeet isClosed_closure
      isIrreducible_singleton.closure hsub
    have := deeper E hEc hEi fun z hz => (P.closure_subset a (hC (hE hz).1)).resolve_left (hE hz).2
    omega

/-- The components of the closure of a stratum of depth `h` have dimension `dim Y - h`. -/
theorem dim_add_depth_eq [NoetherianSpace X] (a : J) {C : Set X}
    (hC : Maximal (fun C => IsClosed C ∧ IsIrreducible C ∧ C ⊆ closure (P.stratum a)) C) :
    P.dim C + P.depth a = P.dim (⋃ a, P.stratum a) := by
  obtain ⟨hCc, hCi, hCa⟩ := hC.prop
  refine le_antisymm (P.dim_add_depth_le a hCc hCi hCa) ?_
  obtain ⟨x, hxC, hxa⟩ := inter_nonempty_of_maximal hC
  obtain ⟨E, hEc, hEi, hCE, hE, hdim⟩ := P.exists_superset_le_dim (P.depth a) hCc hCi
    (hCa.trans ((P.closure_subset a).trans (union_subset
      (subset_iUnion₂_of_subset a le_rfl subset_rfl)
      (iUnion₂_subset fun b hb => subset_iUnion₂_of_subset b (by omega) subset_rfl))))
  have hEa : E ⊆ closure (P.stratum a) := by
    rcases P.subset_deep_or_closure hEi hE with h | ⟨b, hb, h⟩
    · exact absurd (h (hCE hxC)) (disjoint_left.1 (P.disjoint_deep a) hxa)
    · rcases eq_or_ne b a with rfl | hba
      · exact h
      rcases P.closure_subset b (h (hCE hxC)) with hxb | hxd
      · exact absurd hxb (disjoint_left.1 (P.pairwise_disjoint hba.symm) hxa)
      · exact absurd hxd (hb ▸ disjoint_left.1 (P.disjoint_deep a) hxa)
  rwa [hC.eq_of_le ⟨hEc, hEi, hEa⟩ hCE]

/-- A stratum is locally closed. -/
theorem isLocallyClosed_stratum (a : J) : IsLocallyClosed (P.stratum a) := by
  refine ⟨(P.deep (P.depth a + 1))ᶜ, closure (P.stratum a), (P.isClosed_deep _).isOpen_compl,
    isClosed_closure, Set.Subset.antisymm
      (fun x hx => ⟨disjoint_left.1 (P.disjoint_deep a) hx, subset_closure hx⟩)
      fun x hx => (P.closure_subset a hx.2).resolve_right hx.1⟩

/-- If the dimension is the Krull dimension of every non-empty open piece, every component of a
stratum of depth `h` has Krull dimension `dim Y - h`. -/
theorem topologicalKrullDim_component [NoetherianSpace X]
    (hdim : ∀ C U : Set X, IsClosed C → IsIrreducible C → C ⊆ ⋃ a, P.stratum a → IsOpen U →
      (C ∩ U).Nonempty → topologicalKrullDim ↥(C ∩ U) = P.dim C)
    (a : J) {C : Set (P.stratum a)} (hC : C ∈ irreducibleComponents (P.stratum a)) :
    topologicalKrullDim C = ((P.dim (⋃ a, P.stratum a) - P.depth a : ℕ) : WithBot ℕ∞) := by
  obtain ⟨hmax, himg⟩ := maximal_closure_component (P.isLocallyClosed_stratum a) hC
  have heq : Subtype.val '' C = closure (Subtype.val '' C) ∩ (P.deep (P.depth a + 1))ᶜ := by
    refine Set.Subset.antisymm (fun x hx => ⟨subset_closure hx,
      disjoint_left.1 (P.disjoint_deep a) (himg.subset hx).2⟩) fun x hx => ?_
    exact himg.superset ⟨hx.1, (P.closure_subset a (hmax.prop.2.2 hx.1)).resolve_right hx.2⟩
  have hne : (Subtype.val '' C).Nonempty := hC.1.nonempty.image _
  rw [Topology.IsEmbedding.subtypeVal.homeomorphImage C |>.isHomeomorph.topologicalKrullDim_eq]
  have hsubY : closure (Subtype.val '' C) ⊆ ⋃ a, P.stratum a :=
    closure_minimal ((Subtype.coe_image_subset _ C).trans (subset_iUnion P.stratum a))
      P.isClosed_iUnion
  have := P.dim_add_depth_eq a hmax
  rw [(Homeomorph.setCongr heq).isHomeomorph.topologicalKrullDim_eq,
    hdim _ _ hmax.prop.1 hmax.prop.2.1 hsubY (P.isClosed_deep _).isOpen_compl (heq ▸ hne)]
  norm_cast
  omega

end Stratification

end ClassicalLanglands.Schubert
