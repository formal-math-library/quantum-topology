/-
Openness and connected fibres of the tuple of lifted commutators on crosses of handles.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.CommutatorCover
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.CommutatorOpen
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.GraphConnected
import Canon.Goldman.Ergodicity.Proofs.Compact.SmoothExponential
import Mathlib.Analysis.CStarAlgebra.Matrix
import Canon.Lemmas.Goldman.Symplectic.HomChart

/-!
# Crosses of handles over a tuple of values

Fix the product `k` of the lifted commutators of the `n + 1` handles of a representation, so
that the lifted commutators of the first `n` handles determine the last.  On representations all
of whose handles are open points of the commutator the tuple of the first `n` values is open.
Over a set `R` of values the representations with all handles but one in an open set `O` form an
open set, whose fibres are crosses of fibres of the commutator and so preconnected.

## Main results

* `Goldman.CompactErgodicity.Orbit.isOpen_image_commutatorTuple`: the tuple is open.
* `Goldman.CompactErgodicity.Orbit.isOpen_setOf_cross`: the crosses form an open set.
* `Goldman.CompactErgodicity.Orbit.isPreconnected_setOf_cross_inter_preimage`: preconnected
  fibres.
* `Goldman.CompactErgodicity.Orbit.crossSet_geometry`: all three over regular tuples.
-/

open Filter Function Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology commutatorElement Matrix.Norms.L2Operator

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

variable {π : Type*} [Group π] {n : ℕ} (e : π ≃* SurfaceGroup (n + 1))
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  {c : G → G → P} (j : P →* G) (hcomm : ∀ a b, j (c a b) = ⁅a, b⁆) (k : P)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace P] [IsTopologicalGroup P] in
include hcomm in
/-- The product of the lifted commutators of a representation lies in the kernel. -/
theorem map_prod_commutatorLift_genValues (φ : π →* G) :
    j (List.ofFn fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = 1 := by
  have h := map_prod_commutatorLift j (MonoidHom.id G) (c := c) hcomm (genValues e φ)
  rwa [lift_genValues_freeRelator, map_one] at h

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace P] [IsTopologicalGroup P] in
/-- With product `k`, the values are given by the first `n` of them. -/
theorem prod_eq_and_init_eq_iff {v : Fin (n + 1) → P} {M : Fin n → P} :
    (List.ofFn v).prod = k ∧ (fun i => v i.castSucc) = M ↔
      v = Fin.snoc M ((List.ofFn M).prod⁻¹ * k) := by
  constructor
  · rintro ⟨hk, rfl⟩
    funext i
    induction i using Fin.lastCases with
    | cast i => simp
    | last =>
      rw [← hk, List.ofFn_succ', List.prod_concat]
      simp
  · rintro rfl
    refine ⟨?_, by simp⟩
    rw [List.ofFn_succ', List.prod_concat]
    simp

omit [Group G] [IsTopologicalGroup G] [TopologicalSpace P] [IsTopologicalGroup P] in
/-- The fibres of the lifted commutator are preconnected when those of the products of lifted
commutators are connected. -/
theorem isPreconnected_setOf_commutatorLift_eq
    (hfib : ∀ g, 1 ≤ g → ∀ z : P, IsConnected ((fun x : Fin g ⊕ Fin g → G =>
      (List.ofFn fun i => c (x (.inl i)) (x (.inr i))).prod) ⁻¹' {z}))
    (y : P) : IsPreconnected {q : G × G | c q.1 q.2 = y} := by
  convert (hfib 1 le_rfl y).isPreconnected.image
    (fun x : Fin 1 ⊕ Fin 1 → G => (x (.inl 0), x (.inr 0)))
    (by fun_prop : Continuous _).continuousOn using 1
  ext ⟨a, b⟩
  refine ⟨fun h => ⟨Sum.elim (fun _ => a) fun _ => b, by simpa [List.ofFn_succ] using h, rfl⟩, ?_⟩
  rintro ⟨x, hx, ⟨⟩⟩
  simpa [List.ofFn_succ] using hx

include hcomm in
/-- **The tuple is open.**  On an open set of representations with product `k` each of whose
handles is a point at which the lifted commutator maps neighbourhoods to neighbourhoods, the
tuple of the lifted commutators of the first `n` handles is open. -/
theorem isOpen_image_commutatorTuple {N : Set (π →* G)} (hN : IsOpen[homTopology π G] N)
    (hk : ∀ φ ∈ N, (List.ofFn fun i => c (genValues e φ (.inl i))
      (genValues e φ (.inr i))).prod = k)
    (hopen : ∀ φ ∈ N, ∀ i, ∀ T ∈ 𝓝 (genValues e φ (.inl i), genValues e φ (.inr i)),
      (fun q : G × G => c q.1 q.2) '' T ∈ 𝓝 (c (genValues e φ (.inl i)) (genValues e φ (.inr i)))) :
    IsOpen ((fun φ (i : Fin n) =>
      c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) '' N) := by
  let _ := homTopology π G
  obtain ⟨N', hN', rfl⟩ := (isInducing_genValues (G := G) e).isOpen_iff.1 hN
  let τ : (Fin (n + 1) → G × G) → Fin (n + 1) ⊕ Fin (n + 1) → G :=
    fun y => Sum.elim (fun i => (y i).1) fun i => (y i).2
  have hτ : Continuous τ := continuous_pi fun s => by cases s <;> simp [τ] <;> fun_prop
  let ext : (Fin n → P) → Fin (n + 1) → P := fun M => Fin.snoc M ((List.ofFn M).prod⁻¹ * k)
  have hext : Continuous ext := by
    refine Continuous.finSnoc (A := fun _ : Fin (n + 1) => P) continuous_id ?_
    simp only [List.ofFn_eq_map]
    exact (continuous_list_prod _ fun i _ => continuous_apply i).inv.mul continuous_const
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨φ, hφ, rfl⟩
  have hy₀ : τ (fun i => (genValues e φ (.inl i), genValues e φ (.inr i))) = genValues e φ :=
    funext fun s => by cases s <;> rfl
  obtain ⟨I, t, ht, hsub⟩ : ∃ (I : Set (Fin (n + 1))) (t : Fin (n + 1) → Set (G × G)),
      (∀ i, t i ∈ 𝓝 (genValues e φ (.inl i), genValues e φ (.inr i))) ∧ I.pi t ⊆ τ ⁻¹' N' := by
    have h : τ ⁻¹' N' ∈ 𝓝 (fun i => (genValues e φ (.inl i), genValues e φ (.inr i))) :=
      hτ.continuousAt.preimage_mem_nhds (by rw [hy₀]; exact hN'.mem_nhds hφ)
    rw [nhds_pi] at h
    obtain ⟨I, _, t, ht, hsub⟩ := Filter.mem_pi.1 h
    exact ⟨I, t, ht, hsub⟩
  have h₀ : ext (fun i => c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) =
      fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i)) :=
    ((prod_eq_and_init_eq_iff k).1 ⟨hk φ hφ, rfl⟩).symm
  refine mem_of_superset (hext.continuousAt.preimage_mem_nhds (t := univ.pi fun i =>
    (fun q : G × G => c q.1 q.2) '' t i) (h₀ ▸ set_pi_mem_nhds finite_univ fun i _ =>
      hopen φ hφ i (t i) (ht i))) ?_
  intro M hM
  choose y hy hyM using fun i => hM i (mem_univ i)
  obtain ⟨hyk, hyM'⟩ := (prod_eq_and_init_eq_iff k).2 (funext hyM)
  have hrel : FreeGroup.lift (τ y) (freeRelator (n + 1)) = 1 := by
    have h := map_prod_commutatorLift j (MonoidHom.id G) (c := c) hcomm (τ y)
    rw [show (List.ofFn fun i => c (τ y (.inl i)) (τ y (.inr i))).prod = k from hyk] at h
    rw [← hk φ hφ, map_prod_commutatorLift_genValues e j hcomm] at h
    exact h.symm
  refine ⟨homOfValues e (τ y) hrel, ?_, ?_⟩
  · show genValues e (homOfValues e (τ y) hrel) ∈ N'
    rw [genValues_homOfValues]
    exact hsub fun i _ => hy i
  · simp only [genValues_homOfValues]
    exact hyM'

include hcomm in
/-- **The crosses form an open set.** -/
theorem isOpen_setOf_cross (hc : Continuous fun q : G × G => c q.1 q.2) [DiscreteTopology j.ker]
    {R : Set (Fin n → P)} (hR : IsOpen R) {O : Set (G × G)} (hO : IsOpen O) :
    IsOpen[homTopology π G] {φ : π →* G |
      (List.ofFn fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = k ∧
      (fun i : Fin n => c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) ∈ R ∧
      ∃ i, ∀ l, l ≠ i → (genValues e φ (.inl l), genValues e φ (.inr l)) ∈ O} := by
  let _ := homTopology π G
  have hgv : Continuous (genValues (G := G) e) := (isInducing_genValues e).continuous
  have hpair : ∀ i, Continuous fun φ : π →* G =>
      (genValues e φ (.inl i), genValues e φ (.inr i)) := fun i =>
    ((continuous_apply (Sum.inl i)).comp hgv).prodMk ((continuous_apply (Sum.inr i)).comp hgv)
  have hval : ∀ i, Continuous fun φ : π →* G =>
      c (genValues e φ (.inl i)) (genValues e φ (.inr i)) := fun i => hc.comp (hpair i)
  have hprod : Continuous fun φ : π →* G =>
      (List.ofFn fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod := by
    simp only [List.ofFn_eq_map]
    exact continuous_list_prod _ fun i _ => hval i
  refine IsOpen.inter ?_ ((hR.preimage (continuous_pi fun i => hval i.castSucc)).inter ?_)
  · have h : IsOpen {φ : π →* G | (⟨_, MonoidHom.mem_ker.2
        (map_prod_commutatorLift_genValues e j hcomm φ)⟩ : j.ker).1 = k} :=
      (isOpen_discrete {z : j.ker | (z : P) = k}).preimage (hprod.subtype_mk _)
    exact h
  · show IsOpen {φ : π →* G | ∃ i, ∀ l, l ≠ i →
      (genValues e φ (.inl l), genValues e φ (.inr l)) ∈ O}
    simp only [ofPred_exists, ofPred_forall]
    exact isOpen_iUnion fun i => isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun _ =>
      hO.preimage (hpair l)

omit [TopologicalSpace P] [IsTopologicalGroup P] in
include hcomm in
/-- **Preconnected fibres.**  When the fibres of the lifted commutator are preconnected and those
over the entries of the tuples in `R` meet `O`, each fibre of the tuple in the crosses is
preconnected. -/
theorem isPreconnected_setOf_cross_inter_preimage
    (hconn : ∀ z, IsPreconnected {q : G × G | c q.1 q.2 = z}) {R : Set (Fin n → P)}
    {O : Set (G × G)} (hne : ∀ M ∈ R, ∀ i, ∃ q ∈ O,
      c q.1 q.2 = (Fin.snoc M ((List.ofFn M).prod⁻¹ * k) : Fin (n + 1) → P) i)
    (M : Fin n → P) :
    letI := homTopology π G
    IsPreconnected ({φ : π →* G |
      (List.ofFn fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = k ∧
      (fun i : Fin n => c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) ∈ R ∧
      ∃ i, ∀ l, l ≠ i → (genValues e φ (.inl l), genValues e φ (.inr l)) ∈ O} ∩
      (fun φ (i : Fin n) =>
        c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) ⁻¹' {M}) := by
  let _ := homTopology π G
  rcases eq_empty_or_nonempty ({φ : π →* G |
      (List.ofFn fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = k ∧
      (fun i : Fin n => c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) ∈ R ∧
      ∃ i, ∀ l, l ≠ i → (genValues e φ (.inl l), genValues e φ (.inr l)) ∈ O} ∩
      (fun φ (i : Fin n) =>
        c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) ⁻¹' {M}) with
    h | ⟨φ₀, ⟨hk₀, hR₀, -⟩, hM₀⟩
  · exact h ▸ isPreconnected_empty
  set v : Fin (n + 1) → P := Fin.snoc M ((List.ofFn M).prod⁻¹ * k)
  refine (isInducing_genValues e).isPreconnected_image.1 ?_
  have hcross := isPreconnected_pi_cross (X := fun _ : Fin (n + 1) => G × G)
    (F := fun i => {q | c q.1 q.2 = v i}) (O := fun i => O ∩ {q | c q.1 q.2 = v i})
    (fun i => hconn (v i)) (fun i => inter_subset_right) fun i => by
      obtain ⟨q, hq, hqv⟩ := hne M (show M ∈ R from hM₀.out ▸ hR₀) i
      exact ⟨q, hq, hqv⟩
  convert hcross.image
    (fun y : Fin (n + 1) → G × G => Sum.elim (fun i => (y i).1) fun i => (y i).2)
    (continuous_pi fun s => by cases s <;> simp <;> fun_prop).continuousOn using 1
  ext x
  constructor
  · rintro ⟨φ, ⟨⟨hk, -, i, hi⟩, hM⟩, rfl⟩
    have hv := (prod_eq_and_init_eq_iff k).1 ⟨hk, hM⟩
    exact ⟨fun l => (genValues e φ (.inl l), genValues e φ (.inr l)),
      ⟨fun l _ => congrFun hv l, i, fun l hl => ⟨hi l hl, congrFun hv l⟩⟩,
      funext fun s => by cases s <;> rfl⟩
  · rintro ⟨y, ⟨hy, i, hi⟩, rfl⟩
    obtain ⟨hyk, hyM⟩ := (prod_eq_and_init_eq_iff k).2 (funext fun l => hy l (mem_univ l))
    have hrel : FreeGroup.lift
        (Sum.elim (fun i => (y i).1) fun i => (y i).2) (freeRelator (n + 1)) = 1 := by
      have h := map_prod_commutatorLift j (MonoidHom.id G) (c := c) hcomm
        (Sum.elim (fun i => (y i).1) fun i => (y i).2)
      simp only [Sum.elim_inl, Sum.elim_inr] at h
      rw [hyk, ← hk₀, map_prod_commutatorLift_genValues e j hcomm] at h
      exact h.symm
    refine ⟨homOfValues e _ hrel, ⟨⟨?_, ?_, i, ?_⟩, ?_⟩, genValues_homOfValues e _ hrel⟩ <;>
      simp only [genValues_homOfValues, mem_preimage, mem_singleton_iff]
    · exact hyk
    · exact hyM ▸ (show M ∈ R from hM₀.out ▸ hR₀)
    · exact fun l hl => (hi l hl).1
    · exact hyM

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space G] [CompactSpace G] [ConnectedSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

omit [IsTopologicalGroup G] in
include hcomm in
/-- **The crosses over regular tuples.**  Let every pair over the entries of the tuples in `R` fix
only central vectors, and let `O` meet each such fibre of the commutator.  The representations
over `R` with product `k` and all handles but one in `O` form an open set, on which the tuple is
open with preconnected fibres. -/
theorem crossSet_geometry {Bc : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ (h : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) h a) (chartAd 𝓘(ℝ, E) h b) = Bc a b)
    (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
    {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ} (hι : Continuous ι) (hinj : Injective ι)
    {p : P → G ⧸ Subgroup.center G} (hp : IsCoveringMap p)
    (hjp : ∀ x, ((j x : G) : G ⧸ Subgroup.center G) = p x) [DiscreteTopology j.ker]
    (hc : Continuous fun q : G × G => c q.1 q.2)
    (hfib : ∀ g, 1 ≤ g → ∀ z : P, IsConnected ((fun x : Fin g ⊕ Fin g → G =>
      (List.ofFn fun i => c (x (.inl i)) (x (.inr i))).prod) ⁻¹' {z}))
    {O : Set (G × G)} (hO : IsOpen O) {R : Set (Fin n → P)} (hR : IsOpen R)
    (hreg : ∀ M ∈ R, ∀ i : Fin (n + 1), ∀ y, y = (Fin.snoc M ((List.ofFn M).prod⁻¹ * k) :
        Fin (n + 1) → P) i →
      (∀ a b, c a b = y → ∀ x, chartAd 𝓘(ℝ, E) a x = x → chartAd 𝓘(ℝ, E) b x = x →
        x ∈ centerSubmodule 𝓘(ℝ, E) G) ∧ ∃ a b, (a, b) ∈ O ∧ c a b = y)
    (W : Set (π →* G)) (hW : W = {φ ∈ {φ : π →* G |
      (List.ofFn fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = k} |
      (fun i : Fin n => c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) ∈ R ∧
      ∃ i, ∀ l, l ≠ i → (genValues e φ (.inl l), genValues e φ (.inr l)) ∈ O}) :
    letI := homTopology π G
    IsOpen W ∧
      (∀ V, IsOpen V → V ⊆ W → IsOpen ((fun φ (i : Fin n) =>
        c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) '' V)) ∧
      ∀ M ∈ (fun φ (i : Fin n) =>
          c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) '' W,
        IsPreconnected (W ∩ (fun φ (i : Fin n) =>
          c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) ⁻¹' {M}) := by
  subst hW
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨ex, hex, hexs, hex0, -⟩ := exists_smooth_exponential (E := E) hι hinj
  have hconn := isPreconnected_setOf_commutatorLift_eq (c := c) hfib
  refine ⟨isOpen_setOf_cross e j hcomm k hc hR hO, fun V hV hVW =>
    isOpen_image_commutatorTuple e j hcomm k hV (fun φ hφ => (hVW hφ).1) fun φ hφ i T hT => ?_,
    fun M _ => isPreconnected_setOf_cross_inter_preimage e j hcomm k hconn (fun M' hM' i => ?_) M⟩
  · refine commutatorLift_image_mem_nhds hι hinj hex hexs hex0 Bc hB hsym hpos hp hc
      (fun a b => by rw [← hjp, hcomm]) ?_ hT
    exact (hreg _ (hVW hφ).2.1 i _ rfl).1 _ _
      (congrFun ((prod_eq_and_init_eq_iff k).1 ⟨(hVW hφ).1, rfl⟩) i)
  · obtain ⟨a, b, hab, habc⟩ := (hreg M' hM' i _ rfl).2
    exact ⟨(a, b), hab, habc⟩

end Goldman.CompactErgodicity.Orbit
