import Canon.Topology.ThreeManifold.TuraevViro.Growth
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingExists

/-!
# Dehn fillings as quotient spaces

A filling in the sense of the older part of the library whose solid tori are glued by a map of the torus is
homeomorphic to the quotient `DehnFilling` along that map, as both are compact and the target is
Hausdorff.  So the quotient along the linear gluing of a slope is Hausdorff, and locally path
connected over a locally path connected space.

## Main results

* `Export.DehnFillingSpace.nonempty_homeomorph`
* `Export.DehnFillingSpace.exists_linear_gluing`
-/

noncomputable section

open Set Topology

namespace Export.DehnFillingSpace

variable {M : Type} [TopologicalSpace M]

/-- A filling glued by the map `b` is the quotient of the space and the solid torus along `b`. -/
theorem nonempty_homeomorph [CompactSpace M] {N : Type} [TopologicalSpace N] [T2Space N]
    {e : Canon.Torus → M} {s : Canon.Slope} {j : M → N} {h : Unit → Canon.SolidTorus → N}
    (hf : Canon.IsDehnFillingBy (fun _ : Unit => e) (fun _ => s) j h)
    (b : C(Circle × Circle, M))
    (hglue : ∀ t, j (b t) = h () (Canon.SolidTorus.boundaryMap t)) :
    Nonempty (DehnFilling (fun _ : Unit => b) ≃ₜ N) := by
  have hbd : ∀ x, h () x ∈ range j → ∃ t, Canon.SolidTorus.boundaryMap t = x := fun x hx => by
    have h1 : h () x ∈ range j ∩ range (h ()) := ⟨hx, mem_range_self x⟩
    rw [hf.inter_eq ()] at h1
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := h1
    exact ⟨t, (hf.isClosedEmbedding_solidTorus ()).injective ht⟩
  let f : M ⊕ (_ : Unit) × (Circle × Metric.closedBall (0 : ℂ) 1) → N :=
    Sum.elim j fun x => h x.1 x.2
  have hfc : Continuous f := continuous_sumElim.2 ⟨hf.isClosedEmbedding.continuous,
    continuous_sigma fun i => (hf.isClosedEmbedding_solidTorus i).continuous⟩
  let F : DehnFilling (fun _ : Unit => b) → N := Quot.lift f <| by
    rintro _ _ ⟨⟨⟩, z, u, rfl, rfl⟩
    exact (hglue (z, u)).symm
  have hFc : Continuous F := continuous_quot_lift _ hfc
  have hinj : Function.Injective F := by
    have cross : ∀ a x, j a = h () x → (Quot.mk _ (.inl a) : DehnFilling (fun _ : Unit => b)) =
        Quot.mk _ (.inr ⟨(), x⟩) := fun a x hax => by
      obtain ⟨t, rfl⟩ := hbd x ⟨a, hax⟩
      have ha : a = b t := hf.isClosedEmbedding.injective (hax.trans (hglue t).symm)
      subst ha
      exact (Quot.sound ⟨(), t.1, t.2, rfl, rfl⟩).symm
    rintro ⟨a | ⟨⟨⟩, x⟩⟩ ⟨a' | ⟨⟨⟩, x'⟩⟩ hh
    · obtain rfl := hf.isClosedEmbedding.injective (hh : j a = j a')
      rfl
    · exact cross a x' hh
    · exact (cross a' x hh.symm).symm
    · obtain rfl := (hf.isClosedEmbedding_solidTorus ()).injective (hh : h () x = h () x')
      rfl
  have hsurj : Function.Surjective F := by
    intro y
    have hy : y ∈ range j ∪ ⋃ i, range (h i) := hf.union_eq_univ ▸ mem_univ y
    rcases hy with ⟨a, rfl⟩ | hy
    · exact ⟨Quot.mk _ (.inl a), rfl⟩
    · obtain ⟨i, x, rfl⟩ := mem_iUnion.1 hy
      exact ⟨Quot.mk _ (.inr ⟨i, x⟩), rfl⟩
  have : CompactSpace (DehnFilling (fun _ : Unit => b)) :=
    Quot.mk_surjective.compactSpace continuous_quot_mk
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩) hFc⟩

/-- For coprime `p`, `q` some reparametrisation of an embedded torus takes the meridian to the
curve with `p` turns in the first factor and `q` in the second, and the quotient along it is
Hausdorff and locally path connected. -/
theorem exists_linear_gluing [CompactSpace M] [T2Space M] [LocallyPathConnectedSpace M]
    {e : Circle × Circle → M} (he : IsEmbedding e) {p q : ℤ} (hpq : IsCoprime p q) :
    ∃ φ : (Circle × Circle) ≃ₜ (Circle × Circle), (∀ u, φ (1, u) = (u ^ p, u ^ q)) ∧
      T2Space (DehnFilling (fun _ : Unit =>
        (⟨e ∘ φ, he.continuous.comp φ.continuous⟩ : C(Circle × Circle, M)))) ∧
      LocallyPathConnectedSpace (DehnFilling (fun _ : Unit =>
        (⟨e ∘ φ, he.continuous.comp φ.continuous⟩ : C(Circle × Circle, M)))) := by
  obtain ⟨α, β, hαβ⟩ := hpq.symm
  set φ : Canon.Torus ≃ₜ Canon.Torus := Canon.linearGluing q p α β hαβ
  refine ⟨φ, fun u => by simp [φ, Canon.linearGluing], ?_⟩
  obtain ⟨N, _, hT, hL, j, h, hf⟩ := Canon.exists_isDehnFilling he hpq.symm
  obtain ⟨h', hf', hglue⟩ := hf.exists_gluing (fun _ => φ)
    fun _ => Canon.isRepresentedBy_linearGluing hαβ hpq.symm
  obtain ⟨Φ⟩ := nonempty_homeomorph hf' ⟨e ∘ φ, he.continuous.comp φ.continuous⟩
    (hglue ())
  exact ⟨Φ.symm.t2Space, Φ.symm.isQuotientMap.locallyPathConnectedSpace⟩

end Export.DehnFillingSpace

end
