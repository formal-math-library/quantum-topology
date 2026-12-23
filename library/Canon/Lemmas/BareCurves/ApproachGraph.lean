/-
Bare maps near a given one with the same domain are near it at all points.
-/
import Canon.Lemmas.BareCurves.ExactApproach
import Canon.Lemmas.BareCurves.Linear.FormRange

/-!
# The graphs of nearby maps

Bare maps tend to a given one off finitely many points only.  If their domains are the same, then
they tend to it at all points.

## Main result

* `BareCurves.eventually_forall_mem_of_approach`
-/

open Filter Manifold Set SkeinCount Topology

noncomputable section

namespace BareCurves

/-- **Bare maps near** `u` whose domain is that of `u` are uniformly near `u`. -/
theorem eventually_forall_mem_of_approach {X : Type} [TopologicalSpace X] [T2Space X] {L : Set X}
    (u : BareMap L) (P : Finset u.carrier) {U : Set (u.carrier × X)} (hU : IsOpen U)
    (hUu : ∀ p, (p, u.toFun p) ∈ U) :
    ∀ᶠ q in u.exactApproach P, ∀ e : u.carrier ≃ₜ q.1.carrier, ⇑e = q.2 →
      ∀ p, (p, q.1.toFun (e p)) ∈ U := by
  have : LocallyConnectedSpace u.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  obtain ⟨V, hV, hVd⟩ := (P.finite_toSet.image u.toFun).t2_separation
  have h1 (a : u.carrier) : ∃ A B, IsOpen A ∧ IsOpen B ∧ a ∈ A ∧ u.toFun a ∈ B ∧ A ×ˢ B ⊆ U :=
    isOpen_prod_iff.1 hU a (u.toFun a) (hUu a)
  choose A B hA hB haA haB hAB using h1
  -- small neighbourhoods of the values at the points of `P`
  let N (x : X) : Set X := V x ∩ ⋂ b ∈ P, {y | u.toFun b = x → y ∈ B b}
  have hN (x : X) : IsOpen (N x) := by
    refine (hV x).2.inter (isOpen_biInter_finset fun b _ => ?_)
    by_cases h : u.toFun b = x
    · simpa [h] using hB b
    · simp [h]
  have hxN (x : X) : x ∈ N x := by
    refine ⟨(hV x).1, mem_iInter₂.2 fun b _ h => ?_⟩
    rw [← h]
    exact haB b
  have h2 (a : u.carrier) : ∃ K ∈ 𝓝 a, IsClosed K ∧ K ⊆ A a ∩ u.toFun ⁻¹' N (u.toFun a) :=
    exists_mem_nhds_isClosed_subset (inter_mem ((hA a).mem_nhds (haA a))
      (u.continuous_toFun.continuousAt.preimage_mem_nhds ((hN _).mem_nhds (hxN _))))
  choose K hK hKc hKA using h2
  have h3 (a : u.carrier) : ∃ C, (IsOpen C ∧ a ∈ C ∧ IsConnected C) ∧ C ⊆ K a :=
    (LocallyConnectedSpace.open_connected_basis a).mem_iff.1 (hK a)
  choose C hC hCK using h3
  have h4 (a : u.carrier) : ∃ c, c ∈ C a ∧ c ∉ P :=
    nonempty_sdiff_of_finite (hC a).1 ⟨a, (hC a).2.1⟩ P.finite_toSet
  choose c hcC hcP using h4
  let W : Set u.carrier := (⋃ a ∈ P, C a) \ (c '' P)
  have hW : IsOpen W := (isOpen_biUnion fun a _ => (hC a).1).sdiff
    (P.finite_toSet.image c).isClosed
  have hPW : ↑P ⊆ W := fun a ha => ⟨mem_biUnion ha (hC a).2.1, fun ⟨b, _, hb⟩ => hcP b (hb ▸ ha)⟩
  let U' : Set (u.carrier × X) := U ∩ ⋂ a ∈ P, {q | q.1 ∈ K a → q.2 ∈ N (u.toFun a)}
  have hU' : IsOpen U' := by
    refine hU.inter (isOpen_biInter_finset fun a _ => ?_)
    have h5 : {q : u.carrier × X | q.1 ∈ K a → q.2 ∈ N (u.toFun a)} =
        Prod.fst ⁻¹' (K a)ᶜ ∪ Prod.snd ⁻¹' N (u.toFun a) := by
      ext q
      exact imp_iff_not_or
    rw [h5]
    exact ((hKc a).isOpen_compl.preimage continuous_fst).union ((hN _).preimage continuous_snd)
  suffices h : ∀ (v : BareMap L) (e : u.carrier ≃ₜ v.carrier), BareMap.IsExactOff W U' e →
      ∀ p, (p, v.toFun (e p)) ∈ U from
    mem_of_superset (mem_iInf_of_mem W (mem_iInf_of_mem ⟨hW, hPW⟩ (mem_iInf_of_mem U'
      (mem_iInf_of_mem ⟨hU', fun p => ⟨hUu p, mem_iInter₂.2 fun a _ hp => (hKA a hp).2⟩⟩
        (mem_principal_self _))))) fun q hq e he => h q.1 e (he ▸ hq)
  rintro v e ⟨-, hq1, hq2⟩ p
  by_cases hp : p ∈ W
  swap
  · exact (hq1 p hp).1
  obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.1 hp.1
  -- on the connected set `C a` the values stay near `u a`
  have h6 : MapsTo (fun r => v.toFun (e r)) (C a) (⋃ b ∈ P, N (u.toFun b)) := fun r hr => by
    by_cases hrW : r ∈ W
    · obtain ⟨r', hr', h7⟩ := hq2 (e r) fun ⟨s, hs, hsr⟩ => hs (e.injective hsr ▸ hrW)
      obtain ⟨b, hb, hrb⟩ := mem_iUnion₂.1 hr'.1
      exact mem_biUnion hb (mem_iInter₂.1 h7.2 b hb (hCK b hrb))
    · exact mem_biUnion ha (mem_iInter₂.1 (hq1 r hrW).2 a ha (hCK a hr))
  have hf : Continuous fun r => v.toFun (e r) := v.continuous_toFun.comp e.continuous
  have h7 := (hC a).2.2.isPreconnected.subset_left_of_subset_union
    ((hN (u.toFun a)).preimage hf) ((isOpen_biUnion (s := {b ∈ P | u.toFun b ≠ u.toFun a})
      fun b _ => hN (u.toFun b)).preimage hf) ?_ (fun r hr => ?_) ⟨c a, hcC a, ?_⟩
  · exact hAB a ⟨(hKA a (hCK a hpa)).1, mem_iInter₂.1 (h7 hpa).2 a ha rfl⟩
  · refine Disjoint.preimage _ (disjoint_iUnion₂_right.2 fun b hb => ?_)
    exact (hVd (mem_image_of_mem _ ha) (mem_image_of_mem _ hb.1) hb.2.symm).mono inter_subset_left
      inter_subset_left
  · obtain ⟨b, hb, hrb⟩ := mem_iUnion₂.1 (h6 hr)
    by_cases h : u.toFun b = u.toFun a
    · exact .inl (h ▸ hrb)
    · exact .inr (mem_biUnion (show b ∈ {b ∈ (P : Set _) | u.toFun b ≠ u.toFun a} from ⟨hb, h⟩) hrb)
  · exact mem_iInter₂.1 (hq1 (c a) fun h => h.2 ⟨a, ha, rfl⟩).2 a ha (hCK a (hcC a))

end BareCurves
