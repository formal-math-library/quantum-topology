/-
The restricted configurations of finitely many points on and off a knot.
-/
import Canon.Jacobi.KnotCompactification
import Canon.Lemmas.Knot.Circle

/-!
# The restricted configurations of a knot

Let `K` be a knot, `A` a finite set and `B` a part of it.  A restricted configuration places the
elements of `A` at distinct points of space, those of `B` on the knot.  Such placements form a
subspace of `(ℝ³)^A`.  We show that `Jacobi.knotTupleDomain` is this space with the circle cut open
at the parameter `0`: the points on the knot are given by their parameters in `[0, 2π)`.

## Main definition and results

* `Checks.RestrictedConfigurations.restricted B N`: the maps to distinct points, with `B` in `N`.
* `Checks.RestrictedConfigurations.bijOn_knotPosition`: each restricted configuration comes from
  exactly one element of `Jacobi.knotTupleDomain`.
* `Checks.RestrictedConfigurations.exists_homeomorph`: with points of the circle in place of their
  parameters, the two spaces are homeomorphic.
-/

open Set Function Jacobi
open scoped Manifold

namespace Checks.RestrictedConfigurations

/-- The injective maps on `A` which take the elements of `B` into `N`. -/
def restricted {A M : Type*} (B : Set A) (N : Set M) : Set (A → M) :=
  {x | Injective x ∧ MapsTo x B N}

variable (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {t s : ℕ}
  {A : Type*} (e : Fin t ⊕ Fin s ≃ A)

/-- **The restricted configurations of a knot.**  Number the elements of `A` so that those of `B`
come last.  Then the points of the vertices give a bijection from `knotTupleDomain` to the
restricted configurations, a free vertex being allowed on the knot as well. -/
theorem bijOn_knotPosition : BijOn (fun c => Diagram.knotPosition (K 0) c ∘ e.symm)
    (knotTupleDomain (K 0)) (restricted (range (e ∘ Sum.inr)) K.carrier) := by
  have hc : K.carrier = range (K 0) := ciSup_unique
  refine ⟨fun c h => ⟨h.2.comp e.symm.injective, ?_⟩, fun c h d h' H => ?_, fun x h => ?_⟩
  · rintro _ ⟨l, rfl⟩
    rw [hc]
    exact ⟨c.1 l, by simp [Diagram.knotPosition]⟩
  · have H' : ∀ v, Diagram.knotPosition (K 0) c v = Diagram.knotPosition (K 0) d v := fun v => by
      simpa using congrFun H (e v)
    refine Prod.ext (funext fun l => ?_) (funext fun v => H' (.inl v))
    obtain ⟨k, hk⟩ := (K.injective (H' (.inr l)).symm).2
    have hmod : ∀ r ∈ Ico 0 (2 * Real.pi), toIcoMod Real.two_pi_pos 0 r = r := fun r hr =>
      (toIcoMod_eq_self _).2 (by rwa [zero_add])
    rw [← hmod _ (h.1 l), ← hmod _ (h'.1 l)]
    exact (toIcoMod_eq_toIcoMod _).2 ⟨k, by simpa using hk⟩
  · have hB : ∀ l, ∃ r ∈ Ico 0 (2 * Real.pi), K 0 r = x (e (.inr l)) := fun l => by
      obtain ⟨r, hr⟩ := hc.subset (h.2 ⟨l, rfl⟩)
      obtain ⟨r', hr', H⟩ := (K.periodic 0).exists_mem_Ico₀ Real.two_pi_pos r
      exact ⟨r', hr', H.symm.trans hr⟩
    choose u hu hx using hB
    have H : Diagram.knotPosition (K 0) (u, fun v => x (e (.inl v))) = x ∘ e := by
      ext1 (v | l)
      · rfl
      · exact hx l
    refine ⟨(u, fun v => x (e (.inl v))), ⟨hu, ?_⟩, ?_⟩
    · rw [H]
      exact h.1.comp e.injective
    · show Diagram.knotPosition _ _ ∘ e.symm = x
      rw [H, comp_assoc, e.self_comp_symm, comp_id]

/-- Given by points of the circle and of space, the restricted configurations have the topology of
`(ℝ³)^A`, and the points of the circle are the exponentials of the parameters. -/
theorem exists_homeomorph : ∃ h : {c : (Fin s → Circle) × (Fin t → EuclideanSpace ℝ (Fin 3)) |
      Injective (Sum.elim c.2 (K.toCircle 0 ∘ c.1))} ≃ₜ
        restricted (range (e ∘ Sum.inr)) K.carrier,
    (∀ c, (h c : A → _) = Sum.elim c.1.2 (K.toCircle 0 ∘ c.1.1) ∘ e.symm) ∧
      ∀ c ∈ knotTupleDomain (K 0), ∃ hc, (h ⟨(Circle.exp ∘ c.1, c.2), hc⟩ : A → _) =
        Diagram.knotPosition (K 0) c ∘ e.symm := by
  let F : (Fin s → Circle) × (Fin t → EuclideanSpace ℝ (Fin 3)) → A → EuclideanSpace ℝ (Fin 3) :=
    fun c => Sum.elim c.2 (K.toCircle 0 ∘ c.1) ∘ e.symm
  have hK : Topology.IsEmbedding (K.toCircle 0) :=
    ((K.contMDiff_toCircle 0).continuous.isClosedEmbedding (K.injective_toCircle 0)).isEmbedding
  have hF : Topology.IsEmbedding F :=
    (Homeomorph.piCongrLeft (Y := fun _ => EuclideanSpace ℝ (Fin 3)) e.symm).symm.isEmbedding.comp
      (Homeomorph.sumArrowHomeomorphProdArrow.symm.isEmbedding.comp
        ((Topology.IsEmbedding.id.prodMap (.piMap fun _ => hK)).comp
          (Homeomorph.prodComm _ _).isEmbedding))
  have hexp : ∀ c : (Fin s → ℝ) × (Fin t → EuclideanSpace ℝ (Fin 3)),
      Sum.elim c.2 (K.toCircle 0 ∘ Circle.exp ∘ c.1) = Diagram.knotPosition (K 0) c := fun c => by
    ext1 (v | l)
    · rfl
    · exact K.toCircle_exp 0 _
  have himage : F '' {c | Injective (Sum.elim c.2 (K.toCircle 0 ∘ c.1))} =
      restricted (range (e ∘ Sum.inr)) K.carrier := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨c, hc, rfl⟩
      refine ⟨hc.comp e.symm.injective, ?_⟩
      rintro _ ⟨l, rfl⟩
      rw [K.carrier_eq_iUnion_range_toCircle]
      exact mem_iUnion.2 ⟨0, c.1 l, by simp [F]⟩
    · obtain ⟨c, hc, rfl⟩ := (bijOn_knotPosition K e).surjOn hx
      exact ⟨(Circle.exp ∘ c.1, c.2), (congrArg Injective (hexp c)).mpr hc.2,
        congrArg (· ∘ e.symm) (hexp c)⟩
  exact ⟨(hF.homeomorphImage _).trans (.setCongr himage), fun c => rfl, fun c hc =>
    ⟨(congrArg Injective (hexp c)).mpr hc.2, congrArg (· ∘ e.symm) (hexp c)⟩⟩

end Checks.RestrictedConfigurations
