import Canon.Coxeter.ArtinOrbitSpace
import Canon.Lemmas.Coxeter.ArtinKPiOne.Subsystem
import Mathlib.Data.Set.Finite.List

/-!
# The interior of the Tits cone

The points of the interior of the Tits cone are the translates of the points of the closed chamber
whose vanishing coordinates generate a finite subgroup. Near such a point only the finitely many
elements of that subgroup are needed to return to the chamber.

* `CoxeterMatrix.zeroSet`, `CoxeterMatrix.sphericalPairs`, `CoxeterMatrix.tubeComplement`: the
  vanishing coordinates, the fundamental domain over the interior and the complement over it.
* `CoxeterMatrix.mem_interior_titsCone_iff`: the interior of the cone.
* `CoxeterMatrix.chamberIndex`: the element carrying the fundamental domain to a point.
* `CoxeterMatrix.eventually_chamberIndex`: it is locally finite.
* `CoxeterMatrix.actsFreelyProperlyDiscontinuouslyOn_dual`: freeness and proper discontinuity.
-/

open Filter Topology

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- The coordinates that vanish on a form. -/
def zeroSet (x : B → ℝ) : Set B := {s | x s = 0}

/-- The pairs of the fundamental domain whose vanishing real coordinates generate a finite
group. -/
def sphericalPairs : Set ((B → ℝ) × (B → ℝ)) :=
  {q | q ∈ fundamentalPairs ∧ Finite (M.toCoxeterSystem.parabolicSubgroup (zeroSet q.1))}

/-- The complement of the arrangement over the interior of the Tits cone. -/
def tubeComplement : Set ((B → ℝ) × (B → ℝ)) :=
  {p | p.1 ∈ interior M.titsCone ∧ p ∈ M.arrangementComplementDual}

/-- Parabolic subgroups grow with their sets of indices. -/
theorem parabolicSubgroup_mono {S T : Set B} (h : S ⊆ T) :
    M.toCoxeterSystem.parabolicSubgroup S ≤ M.toCoxeterSystem.parabolicSubgroup T :=
  Subgroup.closure_mono (Set.image_mono h)

/-- A subgroup of a finite parabolic subgroup is finite. -/
theorem finite_parabolicSubgroup_of_subset {S T : Set B} (h : S ⊆ T)
    (hT : Finite (M.toCoxeterSystem.parabolicSubgroup T)) :
    Finite (M.toCoxeterSystem.parabolicSubgroup S) :=
  Finite.of_injective _ (Subgroup.inclusion_injective (M.parabolicSubgroup_mono h))

/-- Pairs of a fundamental domain have non-negative real parts. -/
theorem nonneg_of_mem_fundamentalPairs {q : (B → ℝ) × (B → ℝ)}
    (hq : q ∈ fundamentalPairs (B := B)) : 0 ≤ q.1 := fun s => by
  rcases hq s with h | ⟨h, -⟩
  · exact h.le
  · exact h.ge

variable [Fintype B]

/-- The action on `V*` is continuous. -/
theorem continuous_dualTitsRepresentation (w : M.Group) :
    Continuous (M.dualTitsRepresentation w) :=
  (M.dualTitsRepresentation w).continuous_of_finiteDimensional

omit [Fintype B] in
/-- Membership in the Tits cone. -/
theorem mem_titsCone_iff {x : B → ℝ} :
    x ∈ M.titsCone ↔ ∃ w : M.Group, 0 ≤ M.dualTitsRepresentation w x := by
  have hcl : closure {f : B → ℝ | ∀ s, 0 < f s} = {f | 0 ≤ f} := by
    have h : {f : B → ℝ | ∀ s, 0 < f s} = Set.univ.pi fun _ => Set.Ioi (0 : ℝ) := by
      ext f; simp
    rw [h, closure_pi_set]
    ext f
    simp [Pi.le_def]
  simp only [titsCone, hcl, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨w, f, hf, rfl⟩
    exact ⟨w⁻¹, by simpa [← Module.End.mul_apply, ← map_mul] using hf⟩
  · rintro ⟨w, hw⟩
    exact ⟨w⁻¹, _, hw, by simp [← Module.End.mul_apply, ← map_mul]⟩

omit [Fintype B] in
/-- The Tits cone is invariant. -/
theorem preimage_titsCone (w : M.Group) :
    M.dualTitsRepresentation w ⁻¹' M.titsCone = M.titsCone := by
  ext x
  simp only [Set.mem_preimage, M.mem_titsCone_iff]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v * w, by simpa using hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨v * w⁻¹, by simpa [← Module.End.mul_apply, ← map_mul] using hv⟩

/-- The interior of the Tits cone is invariant. -/
theorem dualTitsRepresentation_mem_interior_iff (w : M.Group) (x : B → ℝ) :
    M.dualTitsRepresentation w x ∈ interior M.titsCone ↔ x ∈ interior M.titsCone := by
  have h : ∀ (v : M.Group) (y : B → ℝ), M.dualTitsRepresentation v y ∈ interior M.titsCone →
      y ∈ interior M.titsCone := fun v y hy =>
    interior_maximal ((Set.preimage_mono interior_subset).trans_eq (M.preimage_titsCone v))
      (isOpen_interior.preimage (M.continuous_dualTitsRepresentation v)) hy
  exact ⟨h w x, fun hx => h w⁻¹ _ (by simpa [← Module.End.mul_apply, ← map_mul] using hx)⟩

/-- The complement over the interior of the cone is invariant. -/
theorem pairAct_mem_tubeComplement (w : M.Group) {p : (B → ℝ) × (B → ℝ)}
    (hp : p ∈ M.tubeComplement) : M.pairAct w p ∈ M.tubeComplement :=
  ⟨(M.dualTitsRepresentation_mem_interior_iff w p.1).2 hp.1,
    M.pairAct_mem_arrangementComplementDual w hp.2⟩

variable [DecidableEq B]

/-- A non-negative form has one translate that is non-negative, and only its parabolic subgroup
moves it there. -/
theorem eq_self_of_nonneg {x : B → ℝ} (hx : 0 ≤ x) {w : M.Group}
    (hw : 0 ≤ M.dualTitsRepresentation w x) :
    M.dualTitsRepresentation w x = x ∧
      w ∈ M.toCoxeterSystem.parabolicSubgroup (zeroSet x) := by
  induction hn : M.toCoxeterSystem.length w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases h1 : w = 1
    · subst h1
      simp
    obtain ⟨s, hs⟩ := M.toCoxeterSystem.exists_leftDescent_of_ne_one h1
    have hle : M.dualTitsRepresentation w x s ≤ 0 := by
      rw [M.dualTitsRepresentation_apply]
      exact Finset.sum_nonpos fun r _ =>
        mul_nonpos_of_nonpos_of_nonneg (M.root_nonpos w s hs r) (hx r)
    have h0 : M.dualTitsRepresentation w x s = 0 := le_antisymm hle (hw s)
    have hsw : M.dualTitsRepresentation (M.simple s * w) x = M.dualTitsRepresentation w x := by
      funext r
      simp [M.dualTitsRepresentation_simple_apply' s, h0]
    have hl := M.toCoxeterSystem.isLeftDescent_iff.1 hs
    rw [M.toCoxeterSystem_simple] at hl
    obtain ⟨h2, h3⟩ := ih _ (by omega) (hsw.symm ▸ hw) rfl
    rw [hsw] at h2
    refine ⟨h2, ?_⟩
    have hsJ : M.simple s ∈ M.toCoxeterSystem.parabolicSubgroup (zeroSet x) :=
      Subgroup.subset_closure ⟨s, show x s = 0 by rw [← h0, h2], congrFun M.toCoxeterSystem_simple s⟩
    exact (Subgroup.mul_mem_cancel_left _ hsJ).1 h3

omit [Fintype B] [DecidableEq B] in
/-- The parabolic subgroup of the vanishing coordinates fixes the form. -/
theorem dualTitsRepresentation_eq_self {x : B → ℝ} {w : M.Group}
    (hw : w ∈ M.toCoxeterSystem.parabolicSubgroup (zeroSet x)) :
    M.dualTitsRepresentation w x = x := by
  rw [← range_restrictHom] at hw
  obtain ⟨v, rfl⟩ := hw
  exact M.dualTitsRepresentation_restrictHom_eq_self _ v fun s hs => hs

/-- An element of a parabolic subgroup has a reduced word in its indices. -/
theorem exists_isReduced_of_mem_parabolicSubgroup {T : Set B} {w : M.Group}
    (hw : w ∈ M.toCoxeterSystem.parabolicSubgroup T) :
    ∃ ω : List B, (∀ a ∈ ω, a ∈ T) ∧ M.toCoxeterSystem.IsReduced ω ∧
      M.toCoxeterSystem.wordProd ω = w := by
  rw [← range_restrictHom] at hw
  obtain ⟨v, rfl⟩ := hw
  obtain ⟨ω, hω, rfl⟩ := (M.restrict T).toCoxeterSystem.exists_isReduced v
  have hp : M.toCoxeterSystem.wordProd (ω.map Subtype.val) =
      M.toCoxeterSystem.restrictHom T ((M.restrict T).toCoxeterSystem.wordProd ω) := by
    simp [CoxeterSystem.wordProd, map_list_prod, List.map_map, Function.comp_def,
      restrictHom_simple, toCoxeterSystem_simple]
  refine ⟨ω.map Subtype.val, fun a ha => ?_, ?_, hp⟩
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    exact b.2
  · rw [CoxeterSystem.IsReduced, hp, M.length_restrictHom, hω.eq, List.length_map]

/-- The lengths add in `u v` when `u` has no right descent in `T` and `v` lies in `W_T`. -/
theorem length_mul_of_forall_not_isRightDescent {T : Set B} {u v : M.Group}
    (hu : ∀ s ∈ T, ¬M.toCoxeterSystem.IsRightDescent u s)
    (hv : v ∈ M.toCoxeterSystem.parabolicSubgroup T) :
    M.toCoxeterSystem.length (u * v) =
      M.toCoxeterSystem.length u + M.toCoxeterSystem.length v := by
  obtain ⟨ω, hω, hred, rfl⟩ := M.exists_isReduced_of_mem_parabolicSubgroup hv
  rw [M.length_mul_wordProd hu ω hω hred, hred.eq]

/-- When every index of `T` is a left descent of `a`, each reduced word in `T` is a prefix of
`a`. -/
theorem length_add_of_forall_isLeftDescent {T : Set B} {a : M.Group}
    (ha : ∀ s ∈ T, M.toCoxeterSystem.IsLeftDescent a s) (ω : List B) (hω : ∀ b ∈ ω, b ∈ T)
    (hred : M.toCoxeterSystem.IsReduced ω) :
    ω.length + M.toCoxeterSystem.length ((M.toCoxeterSystem.wordProd ω)⁻¹ * a) =
      M.toCoxeterSystem.length a := by
  induction ω using List.reverseRecOn with
  | nil => simp
  | append_singleton ω s ih =>
    have hω' : ∀ b ∈ ω, b ∈ T := fun b hb => hω b (List.mem_append_left _ hb)
    have hs : s ∈ T := hω s (by simp)
    have hred' : M.toCoxeterSystem.IsReduced ω := by simpa using hred.take ω.length
    have ih' := ih hω' hred'
    have hdesc : ¬M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd ω) s := by
      intro h
      have h1 := M.toCoxeterSystem.isRightDescent_iff.1 h
      have h2 : M.toCoxeterSystem.length (M.toCoxeterSystem.wordProd ω) = ω.length := hred'
      have h3 : M.toCoxeterSystem.length (M.toCoxeterSystem.wordProd (ω ++ [s])) =
          (ω ++ [s]).length := hred
      rw [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton,
        List.length_append, List.length_singleton] at h3
      omega
    have hroot := M.root_nonneg _ s (mt M.toCoxeterSystem.isLeftDescent_inv_iff.1 hdesc)
    have hnp : M.root ((M.toCoxeterSystem.wordProd ω)⁻¹ * a) s ≤ 0 := by
      rw [M.root_mul, ← Finset.univ_sum_single (M.root (M.toCoxeterSystem.wordProd ω)⁻¹ s),
        map_sum]
      refine Finset.sum_nonpos fun r _ => ?_
      rw [← mul_one (M.root _ s r), ← smul_eq_mul, Pi.single_smul, map_smul]
      by_cases hrT : r ∈ T
      · exact smul_nonpos_of_nonneg_of_nonpos (hroot r) (M.root_nonpos a r (ha r hrT))
      · rw [M.root_wordProd_apply_eq_zero hω' s hrT (fun h => hrT (h ▸ hs)), zero_smul]
    have hd : M.toCoxeterSystem.IsLeftDescent ((M.toCoxeterSystem.wordProd ω)⁻¹ * a) s := by
      by_contra hc
      exact M.root_ne_zero _ _ (le_antisymm hnp (M.root_nonneg _ s hc))
    have h1 := M.toCoxeterSystem.isLeftDescent_iff.1 hd
    rw [← mul_assoc] at h1
    rw [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton, mul_inv_rev,
      M.toCoxeterSystem.inv_simple, List.length_append, List.length_singleton]
    omega

/-- A point of the complement of a finite group has a non-negative translate. -/
theorem exists_nonneg_of_finite [Finite M.Group] (f : B → ℝ) :
    ∃ u : M.Group, 0 ≤ M.dualTitsRepresentation u f := by
  have hc : (f, fun _ => (1 : ℝ)) ∈ M.arrangementComplementDual := by
    rintro w s ⟨-, h⟩
    simp only [pairAct, M.dualTitsRepresentation_apply, mul_one] at h
    refine M.root_ne_zero w s (funext fun r => ?_)
    by_cases hd : M.toCoxeterSystem.IsLeftDescent w s
    · exact (Finset.sum_eq_zero_iff_of_nonpos fun r _ => M.root_nonpos w s hd r).1 h r
        (Finset.mem_univ r)
    · exact (Finset.sum_eq_zero_iff_of_nonneg fun r _ => M.root_nonneg w s hd r).1 h r
        (Finset.mem_univ r)
  obtain ⟨u, hu⟩ := M.exists_pairAct_mem_fundamentalPairs hc
  exact ⟨u⁻¹, nonneg_of_mem_fundamentalPairs hu⟩

/-- Near a form of the closed chamber with finite parabolic subgroup, that subgroup carries every
form into the chamber, and there only the same coordinates may vanish. -/
theorem eventually_exists_nonneg {z : B → ℝ} (hz : 0 ≤ z)
    (hJ : Finite (M.toCoxeterSystem.parabolicSubgroup (zeroSet z))) :
    ∀ᶠ x in 𝓝 z, ∃ w ∈ M.toCoxeterSystem.parabolicSubgroup (zeroSet z),
      0 ≤ M.dualTitsRepresentation w x ∧
        zeroSet (M.dualTitsRepresentation w x) ⊆ zeroSet z := by
  classical
  let := Fintype.ofFinite (zeroSet z)
  have := (M.finite_parabolicSubgroup_iff _).1 hJ
  have hev : ∀ᶠ x in 𝓝 z, ∀ w : (M.restrict (zeroSet z)).Group, ∀ s, z s ≠ 0 →
      0 < M.dualTitsRepresentation (M.toCoxeterSystem.restrictHom _ w) x s := by
    refine eventually_all.2 fun w => eventually_all.2 fun s => ?_
    by_cases hs : z s = 0
    · simp [hs]
    have hpos : 0 < M.dualTitsRepresentation (M.toCoxeterSystem.restrictHom _ w) z s := by
      rw [M.dualTitsRepresentation_restrictHom_eq_self _ w fun r hr => hr]
      exact lt_of_le_of_ne (hz s) (Ne.symm hs)
    exact (((continuous_apply s).comp (M.continuous_dualTitsRepresentation _)).continuousAt
      |>.eventually (lt_mem_nhds hpos)).mono fun x h _ => h
  refine hev.mono fun x h => ?_
  obtain ⟨w, hw⟩ := (M.restrict (zeroSet z)).exists_nonneg_of_finite fun r => x r
  refine ⟨M.toCoxeterSystem.restrictHom _ w, by rw [← range_restrictHom]; exact ⟨w, rfl⟩,
    fun s => ?_, fun s hs => by_contra fun hne => (h w s hne).ne' hs⟩
  by_cases hs : z s = 0
  · rw [M.dualTitsRepresentation_restrictHom _ w x ⟨s, hs⟩]
    exact hw ⟨s, hs⟩
  · exact (h w s hs).le

/-- **The interior of the Tits cone**: its forms are the translates of the non-negative forms
whose vanishing coordinates generate a finite group. -/
theorem mem_interior_titsCone_iff {x : B → ℝ} :
    x ∈ interior M.titsCone ↔ ∃ w : M.Group, 0 ≤ M.dualTitsRepresentation w x ∧
      Finite (M.toCoxeterSystem.parabolicSubgroup
        (zeroSet (M.dualTitsRepresentation w x))) := by
  constructor
  · intro hx
    obtain ⟨w, hw⟩ := M.mem_titsCone_iff.1 (interior_subset hx)
    refine ⟨w, hw, ?_⟩
    set z := M.dualTitsRepresentation w x
    have hz : z ∈ interior M.titsCone := (M.dualTitsRepresentation_mem_interior_iff w x).2 hx
    obtain ⟨ε, hε, hεz⟩ : ∃ ε : ℝ, 0 < ε ∧ (fun s => z s - ε) ∈ M.titsCone := by
      have hc : Continuous fun (ε : ℝ) (s : B) => z s - ε := by fun_prop
      have h0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (fun s => z s - ε) ∈ M.titsCone :=
        (hc.continuousAt.eventually (by simpa using mem_interior_iff_mem_nhds.1 hz)).filter_mono
          nhdsWithin_le_nhds
      obtain ⟨ε, h1, h2⟩ := (h0.and (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
      exact ⟨ε, h2, h1⟩
    obtain ⟨v, hv⟩ := M.mem_titsCone_iff.1 hεz
    have ha : ∀ s ∈ zeroSet z, M.toCoxeterSystem.IsLeftDescent v⁻¹ s := by
      intro s hs
      by_contra hc
      have h : 0 ≤ M.dualTitsRepresentation v⁻¹ (M.dualTitsRepresentation v fun r => z r - ε) s := by
        rw [M.dualTitsRepresentation_apply]
        exact Finset.sum_nonneg fun r _ => mul_nonneg (M.root_nonneg _ s hc r) (hv r)
      simp only [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
        Module.End.one_apply, show z s = 0 from hs] at h
      linarith
    have hfin : ((M.toCoxeterSystem.parabolicSubgroup (zeroSet z) : Set M.Group)).Finite := by
      refine ((List.finite_length_le B (M.toCoxeterSystem.length v⁻¹)).image
        M.toCoxeterSystem.wordProd).subset fun g hg => ?_
      obtain ⟨ω, hω, hred, rfl⟩ := M.exists_isReduced_of_mem_parabolicSubgroup hg
      have := M.length_add_of_forall_isLeftDescent ha ω hω hred
      exact ⟨ω, show ω.length ≤ _ by omega, rfl⟩
    exact hfin.to_subtype
  · rintro ⟨w, hw, hJ⟩
    refine (M.dualTitsRepresentation_mem_interior_iff w x).1 (mem_interior_iff_mem_nhds.2 ?_)
    exact (M.eventually_exists_nonneg hw hJ).mono fun y ⟨v, _, hv, _⟩ =>
      M.mem_titsCone_iff.2 ⟨v, hv⟩

/-- The fundamental domain over the interior lies in the complement. -/
theorem sphericalPairs_subset : M.sphericalPairs ⊆ M.tubeComplement := fun q hq =>
  ⟨M.mem_interior_titsCone_iff.2 ⟨1, by simpa using nonneg_of_mem_fundamentalPairs hq.1,
    by simpa using hq.2⟩, M.chamberStar_subset (M.fundamentalPairs_subset hq.1)⟩

/-- Every point of the complement over the interior is moved into the fundamental domain. -/
theorem exists_pairAct_mem_sphericalPairs {p : (B → ℝ) × (B → ℝ)} (hp : p ∈ M.tubeComplement) :
    ∃ u : M.Group, M.pairAct u⁻¹ p ∈ M.sphericalPairs := by
  classical
  obtain ⟨w, hw, hJ⟩ := M.mem_interior_titsCone_iff.1 hp.1
  set J := zeroSet (M.dualTitsRepresentation w p.1)
  let := Fintype.ofFinite J
  have := (M.finite_parabolicSubgroup_iff J).1 hJ
  have hc := M.pairAct_mem_arrangementComplementDual w hp.2
  have hres : ((fun r : J => (M.pairAct w p).1 r), fun r : J => (M.pairAct w p).2 r) ∈
      (M.restrict J).arrangementComplementDual := by
    intro v s hvs
    refine hc (M.toCoxeterSystem.restrictHom J v) s ?_
    simp only [pairAct] at hvs ⊢
    rwa [M.dualTitsRepresentation_restrictHom, M.dualTitsRepresentation_restrictHom]
  obtain ⟨u, hu⟩ := (M.restrict J).exists_pairAct_mem_fundamentalPairs hres
  refine ⟨(M.toCoxeterSystem.restrictHom J u⁻¹ * w)⁻¹, ?_⟩
  rw [inv_inv, pairAct_mul]
  have hfix : (M.pairAct (M.toCoxeterSystem.restrictHom J u⁻¹) (M.pairAct w p)).1 =
      M.dualTitsRepresentation w p.1 :=
    M.dualTitsRepresentation_restrictHom_eq_self J _ fun s hs => hs
  refine ⟨fun s => ?_, by rw [hfix]; exact hJ⟩
  by_cases hs : s ∈ J
  · have h := hu ⟨s, hs⟩
    simp only [pairAct] at h ⊢
    rwa [M.dualTitsRepresentation_restrictHom J u⁻¹ _ ⟨s, hs⟩,
      M.dualTitsRepresentation_restrictHom J u⁻¹ _ ⟨s, hs⟩]
  · exact Or.inl (by rw [hfix]; exact lt_of_le_of_ne (hw s) (Ne.symm hs))

open Classical in
/-- The element `u` for which `u⁻¹ p` lies in the fundamental domain over the interior (the
identity elsewhere). -/
noncomputable def chamberIndex (p : (B → ℝ) × (B → ℝ)) : M.Group :=
  if h : p ∈ M.tubeComplement then (M.exists_pairAct_mem_sphericalPairs h).choose else 1

/-- The defining property of `chamberIndex`. -/
theorem pairAct_chamberIndex_mem {p : (B → ℝ) × (B → ℝ)} (hp : p ∈ M.tubeComplement) :
    M.pairAct (M.chamberIndex p)⁻¹ p ∈ M.sphericalPairs := by
  rw [chamberIndex, dif_pos hp]
  exact (M.exists_pairAct_mem_sphericalPairs hp).choose_spec

/-- Only one element moves a point into the fundamental domain. -/
theorem chamberIndex_eq {p : (B → ℝ) × (B → ℝ)} (hp : p ∈ M.tubeComplement) {u : M.Group}
    (hu : M.pairAct u⁻¹ p ∈ fundamentalPairs (B := B)) : M.chamberIndex p = u := by
  have h : M.pairAct (u⁻¹ * M.chamberIndex p) (M.pairAct (M.chamberIndex p)⁻¹ p) =
      M.pairAct u⁻¹ p := by
    rw [← pairAct_mul, mul_assoc, mul_inv_cancel, mul_one]
  exact (inv_mul_eq_one.1
    (M.eq_one_of_pairAct_mem (M.pairAct_chamberIndex_mem hp).1 (h ▸ hu))).symm

/-- The element of a point of the fundamental domain. -/
theorem chamberIndex_of_mem {q : (B → ℝ) × (B → ℝ)} (hq : q ∈ M.sphericalPairs) :
    M.chamberIndex q = 1 :=
  M.chamberIndex_eq (M.sphericalPairs_subset hq) (by rw [inv_one, pairAct_one]; exact hq.1)

/-- The element of a translate. -/
theorem chamberIndex_pairAct {p : (B → ℝ) × (B → ℝ)} (hp : p ∈ M.tubeComplement) (w : M.Group) :
    M.chamberIndex (M.pairAct w p) = w * M.chamberIndex p :=
  M.chamberIndex_eq (M.pairAct_mem_tubeComplement w hp) <| by
    rw [mul_inv_rev, pairAct_mul, pairAct_inv_self]
    exact (M.pairAct_chamberIndex_mem hp).1

/-- The action over the interior is free. -/
theorem eq_one_of_pairAct_eq_tube {p : (B → ℝ) × (B → ℝ)} (hp : p ∈ M.tubeComplement)
    {w : M.Group} (h : M.pairAct w p = p) : w = 1 := by
  have h' := M.chamberIndex_pairAct hp w
  rw [h] at h'
  exact mul_eq_right.1 h'.symm

/-- Near a point of the fundamental domain the elements lie in the parabolic subgroup of its
vanishing coordinates, no others vanish, and none is a right descent of the element. -/
theorem eventually_chamberIndex_of_mem {q : (B → ℝ) × (B → ℝ)} (hq : q ∈ M.sphericalPairs) :
    ∀ᶠ p in 𝓝 q, p ∈ M.tubeComplement →
      M.chamberIndex p ∈ M.toCoxeterSystem.parabolicSubgroup (zeroSet q.1) ∧
        zeroSet (M.pairAct (M.chamberIndex p)⁻¹ p).1 ⊆ zeroSet q.1 ∧
          ∀ s ∈ zeroSet (M.pairAct (M.chamberIndex p)⁻¹ p).1,
            ¬M.toCoxeterSystem.IsRightDescent (M.chamberIndex p) s := by
  have := hq.2
  set H := M.toCoxeterSystem.parabolicSubgroup (zeroSet q.1)
  have hq0 := nonneg_of_mem_fundamentalPairs hq.1
  have hy : ∀ᶠ p in 𝓝 q, ∀ (w : H) (s : B), (M.pairAct w.1 q).2 s < 0 →
      (M.pairAct w.1 p).2 s < 0 := by
    refine eventually_all.2 fun w => eventually_all.2 fun s => ?_
    by_cases hs : (M.pairAct w.1 q).2 s < 0
    · exact (((continuous_apply s).comp (continuous_snd.comp (M.continuous_pairAct w.1)))
        |>.continuousAt.eventually (gt_mem_nhds hs)).mono fun p h _ => h
    · simp [hs]
  have hx := ((continuous_fst : Continuous fun p : (B → ℝ) × (B → ℝ) => p.1).continuousAt
    (x := q)).eventually
    (M.eventually_exists_nonneg hq0 hq.2)
  filter_upwards [hx, hy] with p ⟨w, hw, hw0, hwJ⟩ hy hp
  set c := M.chamberIndex p
  have hd := M.pairAct_chamberIndex_mem hp
  obtain ⟨h1, h2⟩ := M.eq_self_of_nonneg hw0 (w := c⁻¹ * w⁻¹) (by
    simpa [c, pairAct, ← Module.End.mul_apply, ← map_mul] using nonneg_of_mem_fundamentalPairs hd.1)
  have hz : (M.pairAct c⁻¹ p).1 = M.dualTitsRepresentation w p.1 := by
    simpa [pairAct, ← Module.End.mul_apply, ← map_mul] using h1
  have hc : c ∈ H := by
    have h3 : c⁻¹ * w⁻¹ * w ∈ H := H.mul_mem (M.parabolicSubgroup_mono hwJ h2) hw
    rw [inv_mul_cancel_right] at h3
    exact inv_mem_iff.1 h3
  refine ⟨hc, hz ▸ hwJ, fun s hs hdes => ?_⟩
  have hneg : (M.pairAct c⁻¹ q).2 s < 0 := by
    have hnot := mt (M.lexPos_pairAct_iff hq.1 c⁻¹ s).1
      (not_not.2 (M.toCoxeterSystem.isLeftDescent_inv_iff.2 hdes))
    have hsq : (M.pairAct c⁻¹ q).1 s = 0 := by
      rw [pairAct, M.dualTitsRepresentation_eq_self (inv_mem hc)]
      exact hz ▸ hwJ <| hs
    refine lt_of_le_of_ne (not_lt.1 fun h => hnot (Or.inr ⟨hsq, h⟩)) fun h => ?_
    exact (M.pairAct_mem_arrangementComplementDual c⁻¹ (M.sphericalPairs_subset hq).2) 1 s
      (by rw [pairAct_one]; exact ⟨hsq, h⟩)
  have hpos := hd.1 s
  rcases hpos with h | ⟨-, h⟩
  · exact h.ne' hs
  · exact lt_asymm h (hy ⟨c⁻¹, inv_mem hc⟩ s hneg)

/-- The elements of the points near a point of the complement over the interior. -/
theorem eventually_chamberIndex {p : (B → ℝ) × (B → ℝ)} (hp : p ∈ M.tubeComplement) :
    ∀ᶠ p' in 𝓝 p, p' ∈ M.tubeComplement →
      ∃ v ∈ M.toCoxeterSystem.parabolicSubgroup
          (zeroSet (M.pairAct (M.chamberIndex p)⁻¹ p).1),
        M.chamberIndex p' = M.chamberIndex p * v ∧
          zeroSet (M.pairAct (M.chamberIndex p')⁻¹ p').1 ⊆
            zeroSet (M.pairAct (M.chamberIndex p)⁻¹ p).1 ∧
          ∀ s ∈ zeroSet (M.pairAct (M.chamberIndex p')⁻¹ p').1,
            ¬M.toCoxeterSystem.IsRightDescent v s := by
  set u := M.chamberIndex p
  refine ((M.continuous_pairAct u⁻¹).continuousAt.eventually
    (M.eventually_chamberIndex_of_mem (M.pairAct_chamberIndex_mem hp))).mono fun p' h hp' => ?_
  obtain ⟨h1, h2, h3⟩ := h (M.pairAct_mem_tubeComplement _ hp')
  have he := M.chamberIndex_pairAct hp' u⁻¹
  have hpt : M.pairAct (M.chamberIndex (M.pairAct u⁻¹ p'))⁻¹ (M.pairAct u⁻¹ p') =
      M.pairAct (M.chamberIndex p')⁻¹ p' := by
    rw [he, ← pairAct_mul, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
  rw [hpt] at h2 h3
  exact ⟨_, h1, by rw [he, mul_inv_cancel_left], h2, h3⟩

omit [Fintype B] [DecidableEq B] in
/-- The complement over the interior in the form of the orbit space. -/
theorem tubeArrangementComplement_eq :
    M.tubeArrangementComplement = M.tubeComplement := by
  classical
  have hfix : ∀ (g : M.Group) (i : B) (x : B → ℝ),
      M.dualTitsRepresentation (g * M.toCoxeterSystem.simple i * g⁻¹) x = x ↔
        M.dualTitsRepresentation g⁻¹ x i = 0 := fun g i x => by
    rw [M.toCoxeterSystem_simple, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    constructor
    · intro h
      have h' := congrArg (M.dualTitsRepresentation g⁻¹) h
      rw [← Module.End.mul_apply (M.dualTitsRepresentation g⁻¹), ← map_mul, inv_mul_cancel,
        map_one, Module.End.one_apply] at h'
      have h'' := congrFun h' i
      rw [M.dualTitsRepresentation_simple_apply', geometricCartanMatrix_self] at h''
      linarith
    · intro h
      have h' : M.dualTitsRepresentation (M.simple i) (M.dualTitsRepresentation g⁻¹ x) =
          M.dualTitsRepresentation g⁻¹ x :=
        funext fun r => by simp [M.dualTitsRepresentation_simple_apply', h]
      rw [h', ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  ext p
  simp only [tubeArrangementComplement,
    tubeComplement, Set.mem_ofPred_eq, arrangementComplementDual, pairAct]
  refine and_congr_right fun _ => ⟨fun h w s hws => ?_, ?_⟩
  · have h' := h (w⁻¹ * M.toCoxeterSystem.simple s * w⁻¹⁻¹) ⟨w⁻¹, s, rfl⟩
    rw [hfix, hfix, inv_inv] at h'
    exact h' hws
  · rintro h _ ⟨g, i, rfl⟩
    rw [hfix, hfix]
    exact h g⁻¹ i

/-- **Freeness and proper discontinuity** of the action on the complement over the interior of
the Tits cone. -/
theorem actsFreelyProperlyDiscontinuouslyOn_dual :
    M.dualTitsRepresentation.ActsFreelyProperlyDiscontinuouslyOn
      (M.tubeArrangementComplement) := by
  rw [M.tubeArrangementComplement_eq]
  refine ⟨fun w p hp => M.pairAct_mem_tubeComplement w hp,
    fun p hp w h => M.eq_one_of_pairAct_eq_tube hp h, fun K hK hKc => ?_⟩
  have hfin : (M.chamberIndex '' K).Finite := by
    refine hKc.induction_on (p := fun s => (M.chamberIndex '' (s ∩ M.tubeComplement)).Finite)
      (by simp) (fun s t hst h => h.subset (Set.image_mono (Set.inter_subset_inter_left _ hst)))
      (fun s t hs ht => by rw [Set.union_inter_distrib_right, Set.image_union]; exact hs.union ht)
      (fun p hp => ?_) |>.subset fun u ⟨q, hq, he⟩ => ⟨q, ⟨hq, hK hq⟩, he⟩
    have hJ := (M.pairAct_chamberIndex_mem (hK hp)).2
    refine ⟨_, nhdsWithin_le_nhds (M.eventually_chamberIndex (hK hp)), ?_⟩
    refine ((Set.toFinite (M.toCoxeterSystem.parabolicSubgroup
      (zeroSet (M.pairAct (M.chamberIndex p)⁻¹ p).1) : Set M.Group)).image
      (M.chamberIndex p * ·)).subset ?_
    rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩
    obtain ⟨v, hv, he, -⟩ := hq hq'
    exact ⟨v, hv, he.symm⟩
  refine (hfin.image2 (fun a b => a * b⁻¹) hfin).subset ?_
  rintro w ⟨p, hp, hwp⟩
  refine ⟨_, ⟨_, hwp, rfl⟩, _, ⟨p, hp, rfl⟩, ?_⟩
  rw [show (M.dualTitsRepresentation w p.1, M.dualTitsRepresentation w p.2) = M.pairAct w p from rfl,
    M.chamberIndex_pairAct (hK hp)]
  exact mul_inv_cancel_right _ _

end CoxeterMatrix
