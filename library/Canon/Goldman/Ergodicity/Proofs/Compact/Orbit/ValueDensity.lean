/-
Dense sets of tuples of lifted commutators.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.CrossTuples
import Canon.Lemmas.Goldman.Ergodicity.RelatorLaw
import Canon.Goldman.LiouvilleMeasure

/-!
# Dense sets of tuples of values

The tuples with all entries and closing entry in a dense open set are dense.  An open set of
representations with product `k` of lifted commutators that misses only a null set of classes is
dense among them, so as every tuple is attained its tuples of values are dense.

## Main results

* `Goldman.CompactErgodicity.Orbit.dense_setOf_tuples`: tuples in a dense open set.
* `Goldman.CompactErgodicity.Orbit.dense_image_commutatorTuple`: the values are dense.
-/

open Filter Function Set MeasureTheory
open CharacterVariety (HomConj)
open scoped Topology commutatorElement

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

/-- **Tuples in a dense open set.**  The tuples with all entries, and the closing entry to a given
product, in a dense open set are dense. -/
theorem dense_setOf_tuples {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    {O : Set P} (hO : IsOpen O) (hd : Dense O) (k : P) {n : ℕ} (hn : 1 ≤ n) :
    Dense {x : Fin n → P | (∀ i, x i ∈ O) ∧ (List.ofFn x).prod⁻¹ * k ∈ O} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine dense_iff_inter_open.2 fun U hU hUne => ?_
  obtain ⟨x, hxU, hx⟩ := (dense_pi univ fun (_ : Fin (m + 1)) _ => hd).inter_open_nonempty U hU hUne
  have hx' : ∀ i, x i ∈ O := fun i => hx i (mem_univ i)
  set a := (List.ofFn fun i : Fin m => x i.castSucc).prod
  set V : Set P := O ∩ (fun y => update x (Fin.last m) y) ⁻¹' U
  have hV : IsOpen V := hO.inter (hU.preimage (continuous_const.update _ continuous_id))
  have hVne : V.Nonempty := ⟨x (Fin.last m), hx' _, by simpa [update_eq_self] using hxU⟩
  obtain ⟨_, ⟨y, ⟨hyO, hyU⟩, rfl⟩, hy⟩ := hd.inter_open_nonempty ((fun y => (a * y)⁻¹ * k) '' V)
    ((((Homeomorph.mulLeft a).trans (Homeomorph.inv P)).trans
      (Homeomorph.mulRight k)).isOpenMap V hV) (hVne.image _)
  refine ⟨update x (Fin.last m) y, hyU, fun i => ?_, ?_⟩
  · induction i using Fin.lastCases with
    | last => simpa using hyO
    | cast i => simpa [update_of_ne i.castSucc_ne_last] using hx' i.castSucc
  · rw [List.ofFn_succ', List.prod_concat]
    simpa [a, update_of_ne (Fin.castSucc_ne_last _)] using hy

variable {π : Type*} [Group π] {n : ℕ} (e : π ≃* SurfaceGroup (n + 1))
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  {c : G → G → P} (j : P →* G) (hcomm : ∀ a b, j (c a b) = ⁅a, b⁆) {k : P}

include hcomm in
/-- **The values are dense.**  An open set `W` of representations with product `k` of lifted
commutators, off whose complement there only a null set of classes is found, has dense tuples of
the first `n` values, as every element is a lifted commutator. -/
theorem dense_image_commutatorTuple (hc : Continuous fun q : G × G => c q.1 q.2)
    [DiscreteTopology j.ker]
    (hfib : ∀ g, 1 ≤ g → ∀ z : P, IsConnected ((fun x : Fin g ⊕ Fin g → G =>
      (List.ofFn fun i => c (x (.inl i)) (x (.inr i))).prod) ⁻¹' {z}))
    (hk : j k = 1)
    {ν : letI := homConjTopology π G; @Measure (HomConj π G) (borel (HomConj π G))}
    (hne : ∀ V : Set (π →* G), IsOpen[homTopology π G] V → V.Nonempty →
      ν (HomConj.mk '' V) ≠ 0)
    {W : Set (π →* G)}
    (hW : ν (HomConj.mk '' ({φ : π →* G | (List.ofFn fun i =>
      c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = k} \ W)) = 0) :
    Dense ((fun (φ : π →* G) (i : Fin n) =>
      c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) '' W) := by
  let _ := homTopology π G
  set Ck := {φ : π →* G | (List.ofFn fun i =>
      c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod = k}
  have hCk : IsOpen Ck := by
    simpa [Ck] using isOpen_setOf_cross e j hcomm k hc (R := univ) isOpen_univ (O := univ)
      isOpen_univ
  have hval : Continuous fun (φ : π →* G) (i : Fin n) =>
      c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc)) :=
    continuous_pi fun i => hc.comp (((continuous_apply (Sum.inl i.castSucc)).comp
      (isInducing_genValues e).continuous).prodMk ((continuous_apply (Sum.inr i.castSucc)).comp
        (isInducing_genValues e).continuous))
  have hdense : Ck ⊆ closure W := by
    by_contra h
    obtain ⟨φ, hφ, hφW⟩ := not_subset.1 h
    exact hne _ (hCk.sdiff isClosed_closure) ⟨φ, hφ, hφW⟩
      (measure_mono_null (image_mono (sdiff_subset_sdiff_right subset_closure)) hW)
  have hsurj : ∀ z, ∃ q : G × G, c q.1 q.2 = z := fun z => by
    obtain ⟨x, hx⟩ := (hfib 1 le_rfl z).nonempty
    exact ⟨(x (.inl 0), x (.inr 0)), by simpa [List.ofFn_succ] using hx⟩
  intro M
  choose q hq using fun i => hsurj ((Fin.snoc M ((List.ofFn M).prod⁻¹ * k) : Fin (n + 1) → P) i)
  set y : Fin (n + 1) ⊕ Fin (n + 1) → G := Sum.elim (fun i => (q i).1) fun i => (q i).2
  obtain ⟨hyk, hyM⟩ := (prod_eq_and_init_eq_iff k).2 (funext hq)
  have hrel : FreeGroup.lift y (freeRelator (n + 1)) = 1 := by
    have h := map_prod_commutatorLift j (MonoidHom.id G) (c := c) hcomm y
    simp only [y, Sum.elim_inl, Sum.elim_inr] at h
    rw [hyk, hk] at h
    exact h.symm
  exact image_closure_subset_closure_image hval
    ⟨homOfValues e y hrel, hdense (by simpa [Ck, genValues_homOfValues, y] using hyk),
      by simpa [genValues_homOfValues, y] using hyM⟩

end Goldman.CompactErgodicity.Orbit
