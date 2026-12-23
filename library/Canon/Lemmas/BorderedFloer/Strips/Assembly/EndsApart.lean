/-
Different ends at east infinity are apart.
-/
import Canon.Lemmas.BorderedFloer.CountModule.EndChords
import Canon.Lemmas.BorderedFloer.Strips.Assembly.ChordsOfImage
import Canon.Lemmas.BorderedFloer.Strips.Assembly.OrbitSpace

/-!
# Different ends at east infinity are apart

An end at east infinity is given by a level, the changed chords and a point of a moduli space.
Different ends have different lists of chords or different points, so their tautological maps are
not translates, and then the orbits near the one are not near the other.

## Main results

* `FloerAnalysis.Orbits.exists_disjoint_nhds`: maps that are no translates have apart orbits.
* `BorderedFloer.Strips.translate_ne_of_ne`: different chords or points give no translates.
* `BorderedFloer.Strips.not_translates_of_twoStory_ne`: different pairs of two stories.
* `BorderedFloer.Strips.set_ne_set`, `BorderedFloer.Strips.set_ne_collide`,
  `BorderedFloer.Strips.collide_ne_collide`: different ends have different lists or points.
-/

open Set Metric Filter
open scoped Topology

noncomputable section

namespace FloerAnalysis.Orbits

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  (M : Set C(closedBall (0 : ℂ) 1, X))

/-- **Maps that are no translates have apart orbits.** -/
theorem exists_disjoint_nhds {w w' : C(closedBall (0 : ℂ) 1, X)} (hw : ∃ z z', w z ≠ w z')
    (hw' : ∃ z z', w' z ≠ w' z') (hne : ∀ τ, translate τ w ≠ w') :
    ∃ U ∈ 𝓝 w, ∃ U' ∈ 𝓝 w', Disjoint (mk M '' (Subtype.val ⁻¹' U))
      (mk M '' (Subtype.val ⁻¹' U')) := by
  set M₁ := {u : C(closedBall (0 : ℂ) 1, X) | ∃ z z', u z ≠ u z'}
  have hinv : ∀ τ, ∀ u ∈ M₁, translate τ u ∈ M₁ := fun τ u hu => exists_translate_ne hu τ
  have := t2Space hinv fun u hu => hu
  let p : M₁ := ⟨w, hw⟩
  let p' : M₁ := ⟨w', hw'⟩
  obtain ⟨S, S', hS, hS', hpS, hpS', hdis⟩ := t2_separation (show mk M₁ p ≠ mk M₁ p' from
    fun he => (mk_eq_mk_iff.1 he).elim fun τ hτ => hne τ hτ)
  have hc : Continuous (mk M₁) := continuous_quotient_mk'
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 (hS.preimage hc)
  obtain ⟨U', hU', hUe'⟩ := isOpen_induced_iff.1 (hS'.preimage hc)
  refine ⟨U ∩ {u | u ∈ M₁}, inter_mem (hU.mem_nhds ((Set.ext_iff.1 hUe p).2 hpS)) ?_, U',
    hU'.mem_nhds ((Set.ext_iff.1 hUe' p').2 hpS'), ?_⟩
  · obtain ⟨z, z', hz⟩ := hw
    exact mem_of_superset ((isOpen_ne_fun (continuous_eval_const z)
      (continuous_eval_const z')).mem_nhds hz) fun u hu => ⟨z, z', hu⟩
  rw [disjoint_left]
  rintro _ ⟨a, ⟨ha, ha'⟩, rfl⟩ ⟨b, hb, he⟩
  obtain ⟨τ, hτ⟩ := mk_eq_mk_iff.1 he.symm
  have hb' : b.1 ∈ M₁ := hτ ▸ hinv τ _ ha'
  exact disjoint_left.1 hdis ((Set.ext_iff.1 hUe ⟨a.1, ha'⟩).1 ha)
    ((mk_eq_mk_iff.2 ⟨τ, hτ⟩ : mk M₁ ⟨a.1, ha'⟩ = mk M₁ ⟨b.1, hb'⟩) ▸
      (Set.ext_iff.1 hUe' ⟨b.1, hb'⟩).1 hb)

end FloerAnalysis.Orbits

namespace BorderedFloer.Strips

open AnalyticBorderedDiagram FloerAnalysis HeegaardFloer

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {x y x' y' : H.Generator} {n n' : H.Surface → ℤ}
  {ρs ρ₁ ρ₂ : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- **Different chords or points give no translates.** -/
theorem translate_ne_of_ne
    {v v' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hv : v ∈ tautMaps H J x y n ρ₁) (hv' : v' ∈ tautMaps H J x' y' n' ρ₂)
    (hne : (ρ₁, H.translates (graph H v)) ≠ (ρ₂, H.translates (graph H v'))) (τ : ℝ) :
    FloerAnalysis.translate τ v ≠ v' := by
  rintro rfl
  refine hne (Prod.ext ?_ (translates_graph_translate τ v).symm)
  have h₂ : H.translates (graph H v) ∈ H.imageModuliSpace J x' y' n' ρ₂ := by
    rw [← translates_graph_translate τ v]
    exact ⟨_, graph_mem_curves hv', rfl⟩
  exact chords_eq_of_mem_moduliSpace ⟨_, graph_mem_curves hv, rfl⟩ h₂

/-- **Different two-story ends have no translated pairs.** -/
theorem not_translates_of_twoStory_ne {w w' : H.Generator} {l l' : ℕ} (hl : l ≤ ρs.length)
    (hl' : l' ≤ ρs.length) {n₁ n₁' : H.Surface → ℤ}
    {v₁ v₂ v₁' v₂' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (h₁ : v₁ ∈ tautMaps H J x w n₁ (ρs.take l))
    (h₁' : v₁' ∈ tautMaps H J x w' n₁' (ρs.take l'))
    (hne : (w, l, H.translates (graph H v₁), H.translates (graph H v₂)) ≠
      (w', l', H.translates (graph H v₁'), H.translates (graph H v₂'))) :
    ¬ ((∃ a, FloerAnalysis.translate a v₁' = v₁) ∧ ∃ a, FloerAnalysis.translate a v₂' = v₂) := by
  rintro ⟨⟨a, rfl⟩, b, rfl⟩
  rw [translates_graph_translate, translates_graph_translate] at hne
  have hm : H.translates (graph H v₁') ∈ H.imageModuliSpace J x w n₁ (ρs.take l) := by
    rw [← translates_graph_translate a v₁']
    exact ⟨_, graph_mem_curves h₁, rfl⟩
  have hm' : H.translates (graph H v₁') ∈ H.imageModuliSpace J x w' n₁' (ρs.take l') :=
    ⟨_, graph_mem_curves h₁', rfl⟩
  refine hne (Prod.ext (ends_eq_of_mem_moduliSpace hm hm').2 (Prod.ext ?_ rfl))
  have := congrArg List.length (chords_eq_of_mem_moduliSpace hm hm')
  simpa [hl, hl'] using this

/-- A weak splitting and a weak shuffle change the set. -/
theorem ne_of_isWeak {m : ℕ} {ρ τ : Finset (Fin m × Fin m)}
    (h : IsWeakSplitting ρ τ ∨ IsWeakShuffle ρ τ) : τ ≠ ρ := by
  rintro rfl
  rcases h with ⟨a, b, c, -, -, -, hab, -, he⟩ | ⟨a, b, c, d, -, -, -, -, -, hac, -, he⟩
  · exact hab (he ▸ Finset.mem_insert_self _ _)
  · exact hac (he ▸ Finset.mem_insert_self _ _)

/-- Different changes of one level each give different lists. -/
theorem set_ne_set {α : Type*} {L : List α} {l l' : ℕ} (hl : l < L.length)
    {τ τ' : α} (hτ : τ ≠ L[l]) (hne : (l, τ) ≠ (l', τ')) : L.set l τ ≠ L.set l' τ' := by
  intro he
  have h := congrArg (fun M : List α => M[l]?) he
  simp only [List.getElem?_set] at h
  rcases eq_or_ne l' l with rfl | hne'
  · simp only [hl, if_pos] at h
    exact hne (by simpa using h)
  · simp only [if_neg hne', hl, if_pos, List.getElem?_eq_getElem hl, Option.some_inj] at h
    exact hτ h

/-- A change of one level is no collision of two. -/
theorem set_ne_collide {α : Type*} {L : List α} {l l' : ℕ} (hl' : l' + 1 < L.length) {τ σ : α} :
    L.set l τ ≠ L.take l' ++ σ :: L.drop (l' + 2) := fun he => by
  have := congrArg List.length he
  simp only [List.length_set, List.length_append, List.length_take, List.length_cons,
    List.length_drop] at this
  omega

/-- A chord that goes up has positive multiplicities at its start. -/
theorem mult_ne_zero {m : ℕ} {ρ : Finset (Fin m × Fin m)} (hρ : ∀ c ∈ ρ, c.1 < c.2)
    (hne : ρ.Nonempty) : ChordIota.mult ρ ≠ 0 := by
  obtain ⟨c, hc⟩ := hne
  have h : ∀ (c : Fin m × Fin m) (p : Fin m), 0 ≤ twiceMultiplicity c p := fun c p => by
    unfold twiceMultiplicity
    split_ifs <;> norm_num
  intro h0
  have h1 := Finset.single_le_sum (f := fun d => twiceMultiplicity d c.1) (fun d _ => h d c.1) hc
  have h2 : ∑ d ∈ ρ, twiceMultiplicity d c.1 = 0 := congrFun h0 c.1
  rw [h2] at h1
  simp [twiceMultiplicity, hρ c hc] at h1

/-- **Different collisions give different lists**: a join without loss is not the first set. -/
theorem collide_ne_collide {o : Finset (Fin (2 * k))} (hm : IsStronglyBoundaryMonotone Z o ρs)
    (hne : ∀ ρ ∈ ρs, ρ.Nonempty) {l l' : ℕ} (hl : l + 1 < ρs.length) (hll : l < l')
    {σ : Finset (Fin (4 * k) × Fin (4 * k))}
    (hcard : (joinChordSets (ρs[l]'(by omega)) ρs[l + 1]).card +
      (composablePairs (ρs[l]'(by omega)) ρs[l + 1]).card =
        (ρs[l]'(by omega)).card + (ρs[l + 1]).card) :
    ρs.take l ++ joinChordSets (ρs[l]'(by omega)) ρs[l + 1] :: ρs.drop (l + 2) ≠
      ρs.take l' ++ σ :: ρs.drop (l' + 2) := by
  intro he
  have hl₀ : l < ρs.length := by omega
  have h := congrArg (fun M : List _ => M[l]?) he
  have hlen : (ρs.take l).length = l := by simp [hl₀.le]
  rw [List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self, List.getElem?_cons_zero,
    List.getElem?_append_left (by rw [List.length_take]; omega), List.getElem?_take,
    if_pos hll, List.getElem?_eq_getElem hl₀] at h
  obtain ⟨-, hup, hlev⟩ := hm
  have hinj : ∀ m (hm : m < ρs.length),
      InjOn Prod.fst (ρs[m] : Set (Fin (4 * k) × Fin (4 * k))) ∧
        InjOn Prod.snd (ρs[m] : Set (Fin (4 * k) × Fin (4 * k))) := fun m hm =>
    ⟨fun c hc d hd e => (hlev ⟨m, hm⟩).1 hc hd (congrArg Z.matching e),
      fun c hc d hd e => (hlev ⟨m, hm⟩).2.1 hc hd (congrArg Z.matching e)⟩
  obtain ⟨a₁, a₂⟩ := hinj l hl₀
  obtain ⟨b₁, b₂⟩ := hinj (l + 1) hl
  have hmult := (mult_joinChordSets a₁ a₂ b₁ b₂ (hup _ (List.getElem_mem _))
    (hup _ (List.getElem_mem _)) ((card_joinChordSets_eq_iff a₁ a₂ b₁ b₂).1 hcard)).1
  rw [Option.some_inj.1 h] at hmult
  exact mult_ne_zero (hup _ (List.getElem_mem hl)) (hne _ (List.getElem_mem _))
    (by simpa using hmult)

end BorderedFloer.Strips
