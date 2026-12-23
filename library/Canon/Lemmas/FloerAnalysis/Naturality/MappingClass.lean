/-
Actions of the based mapping class group from maps induced by based diffeomorphisms.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.BasedDiffeomorphism
import Canon.Surface.MappingClassGroup
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Actions of the based mapping class group

Given modules `M s` for the `Spin^c` structures of a based manifold and, for each based
diffeomorphism carrying `s` to `s'`, exactly one induced isomorphism from `M s` to `M s'`,
functorial and invariant under isotopy, the mapping class group acts on the direct sum of the
modules and the stabiliser of a structure on its module.

## Main definitions

* `FloerAnalysis.BasedDiffeomorphism.ofDiffeoGroup`: a based diffeomorphism from a member of the
  group of diffeomorphisms fixing the basepoint.
* `FloerAnalysis.IsInducedFamily Ind`: the properties of the induced isomorphisms.

## Main results

* `FloerAnalysis.IsInducedFamily.exists_action`: the action on the sum.
* `FloerAnalysis.IsInducedFamily.exists_stabiliser_action`: the action of a stabiliser.
-/

open scoped Manifold ContDiff DirectSum

noncomputable section

namespace FloerAnalysis

variable {X : BasedThreeManifold}

/-- A member of the group of diffeomorphisms of the manifold with one marked point as a based
diffeomorphism. -/
def BasedDiffeomorphism.ofDiffeoGroup
    (g : Surface.diffeoGroup X.orientation {X.basepoint}) : BasedDiffeomorphism X X where
  toDiffeomorph := ⟨g.1.toEquiv, g.2.1.1.1, g.2.1.1.2.1⟩
  preserves := g.2.1.1.2.2
  map_basepoint := Set.mem_singleton_iff.1 (g.2.2.subset (Set.mem_image_of_mem _ rfl))

namespace BasedDiffeomorphism

/-- A based diffeomorphism with the values of a member of the group is that of the member. -/
theorem eq_ofDiffeoGroup {g : Surface.diffeoGroup X.orientation {X.basepoint}}
    {d : BasedDiffeomorphism X X} (h : ∀ p, d p = g.1 p) : d = ofDiffeoGroup g :=
  ext h

/-- The product of two members gives the composite. -/
theorem ofDiffeoGroup_mul (g h : Surface.diffeoGroup X.orientation {X.basepoint}) :
    ofDiffeoGroup (g * h) = (ofDiffeoGroup g).comp (ofDiffeoGroup h) :=
  ext fun _ => rfl

/-- The unit gives the identity. -/
theorem ofDiffeoGroup_one :
    ofDiffeoGroup (1 : Surface.diffeoGroup X.orientation {X.basepoint}) =
      BasedDiffeomorphism.id X :=
  ext fun _ => rfl

/-- Members of one mapping class give isotopic based diffeomorphisms. -/
theorem areIsotopic_ofDiffeoGroup {g h : Surface.diffeoGroup X.orientation {X.basepoint}}
    (e : (QuotientGroup.mk g : Surface.Mod X.orientation {X.basepoint}) = QuotientGroup.mk h) :
    (ofDiffeoGroup g).AreIsotopic (ofDiffeoGroup h) := by
  obtain ⟨F, hF, hs, h0, h1⟩ := Surface.Mod.mk_eq_mk_iff.1 e
  exact ⟨fun t => ofDiffeoGroup ⟨F t, hF t⟩, hs,
    fun x => congrArg (fun k : X.carrier ≃ₜ X.carrier => k x) h0,
    fun x => congrArg (fun k : X.carrier ≃ₜ X.carrier => k x) h1⟩

end BasedDiffeomorphism

open BasedDiffeomorphism

variable {R : Type*} [Semiring R] {M : X.SpinClass → Type*} [∀ s, AddCommMonoid (M s)]
  [∀ s, Module R (M s)]

/-- Every based diffeomorphism that carries one structure to another induces exactly one
isomorphism of their modules, composites induce composites and isotopic ones the same. -/
structure IsInducedFamily
    (Ind : ∀ (_ : BasedDiffeomorphism X X) (s s' : X.SpinClass), (M s ≃ₗ[R] M s') → Prop) :
    Prop where
  /-- Induced isomorphisms exist and are unique. -/
  existsUnique : ∀ d s s', d.PushesForward s s' → ∃! F, Ind d s s' F
  /-- They occur only between a structure and its image. -/
  pushesForward : ∀ {d s s' F}, Ind d s s' F → d.PushesForward s s'
  /-- They compose. -/
  comp : ∀ {d e : BasedDiffeomorphism X X} {s s' s'' F G}, Ind d s s' F → Ind e s' s'' G →
    Ind (e.comp d) s s'' (F.trans G)
  /-- They are invariant under isotopy. -/
  congr : ∀ {d d' : BasedDiffeomorphism X X}, d.AreIsotopic d' →
    ∀ {s s' F}, Ind d s s' F → Ind d' s s' F

namespace IsInducedFamily

variable {Ind : ∀ (_ : BasedDiffeomorphism X X) (s s' : X.SpinClass), (M s ≃ₗ[R] M s') → Prop}
  (hI : IsInducedFamily Ind)
include hI

/-- The identity induces the identity. -/
theorem ind_id (s : X.SpinClass) : Ind (BasedDiffeomorphism.id X) s s (LinearEquiv.refl R _) := by
  obtain ⟨F, hF, hu⟩ := hI.existsUnique _ s s (pushesForward_id s)
  have h := hI.comp hF hF
  rw [BasedDiffeomorphism.id_comp] at h
  have e := hu _ h
  suffices F = LinearEquiv.refl R _ from this ▸ hF
  exact LinearEquiv.ext fun x => F.injective (LinearEquiv.congr_fun e x)

/-- **The action on the sum.** -/
theorem exists_action [DecidableEq X.SpinClass] :
    ∃ A : Surface.Mod X.orientation {X.basepoint} →* ((⨁ s, M s) ≃ₗ[R] (⨁ s, M s)),
      ∀ (g : Surface.diffeoGroup X.orientation {X.basepoint}) (d : BasedDiffeomorphism X X),
        (∀ p, d p = g.1 p) → ∀ s s' F, Ind d s s' F → ∀ x,
          A (QuotientGroup.mk g) (DirectSum.of M s x) = DirectSum.of M s' (F x) := by
  choose t ht using fun (d : BasedDiffeomorphism X X) s => (d.existsUnique_pushesForward s).exists
  choose F hF using fun d s => (hI.existsUnique d s (t d s) (ht d s)).exists
  let T : BasedDiffeomorphism X X → Module.End R (⨁ s, M s) := fun d =>
    DirectSum.toModule R _ _ fun s =>
      (DirectSum.lof R _ M (t d s)).comp (F d s).toLinearMap
  have hT : ∀ {d s s' G}, Ind d s s' G → ∀ x,
      T d (DirectSum.lof R _ M s x) = DirectSum.lof R _ M s' (G x) := by
    intro d s s' G hG x
    obtain rfl : s' = t d s := (hI.pushesForward hG).unique (ht d s)
    obtain rfl : G = F d s := (hI.existsUnique d s _ (ht d s)).unique hG (hF d s)
    simp [T, DirectSum.toModule_lof]
  have hTc : ∀ d e : BasedDiffeomorphism X X, T (e.comp d) = T e * T d := fun d e =>
    DirectSum.linearMap_ext R fun s => LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, Module.End.mul_apply]
      rw [hT (hI.comp (hF d s) (hF e _)) x, hT (hF d s) x, hT (hF e _)]
      rfl
  have hT1 : T (BasedDiffeomorphism.id X) = 1 :=
    DirectSum.linearMap_ext R fun s => LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, Module.End.one_apply]
      rw [hT (hI.ind_id s) x]
      rfl
  let ρ : Surface.diffeoGroup X.orientation {X.basepoint} →* Module.End R (⨁ s, M s) :=
    { toFun := fun g => T (ofDiffeoGroup g)
      map_one' := by rw [ofDiffeoGroup_one]; exact hT1
      map_mul' := fun g h => by rw [ofDiffeoGroup_mul]; exact hTc _ _ }
  let σ : Surface.diffeoGroup X.orientation {X.basepoint} →* ((⨁ s, M s) ≃ₗ[R] (⨁ s, M s)) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv R _).toMonoidHom.comp ρ.toHomUnits
  have hσ : Surface.smoothIsotopicToOne X.orientation {X.basepoint} ≤ σ.ker := by
    intro g hg
    have e : (QuotientGroup.mk g : Surface.Mod X.orientation {X.basepoint}) = QuotientGroup.mk 1 :=
      (QuotientGroup.eq_one_iff g).2 hg
    refine LinearEquiv.toLinearMap_injective ?_
    show T (ofDiffeoGroup g) = 1
    refine DirectSum.linearMap_ext R fun s => LinearMap.ext fun x => ?_
    have h := hI.congr (areIsotopic_ofDiffeoGroup e.symm)
      (by rw [ofDiffeoGroup_one]; exact hI.ind_id s)
    simp only [LinearMap.comp_apply, Module.End.one_apply]
    rw [hT h x]
    rfl
  refine ⟨QuotientGroup.lift _ σ hσ, fun g d hd s s' G hG x => ?_⟩
  rw [eq_ofDiffeoGroup hd] at hG
  exact hT hG x

/-- **The action of the stabiliser of a structure.** -/
theorem exists_stabiliser_action (s : X.SpinClass) :
    ∃ (S : Subgroup (Surface.Mod X.orientation {X.basepoint})) (A : S →* (M s ≃ₗ[R] M s)),
      ∀ (g : Surface.diffeoGroup X.orientation {X.basepoint}) (d : BasedDiffeomorphism X X),
        (∀ p, d p = g.1 p) → (QuotientGroup.mk g ∈ S ↔ d.PushesForward s s) ∧
          ∀ hg F, Ind d s s F → A ⟨QuotientGroup.mk g, hg⟩ = F := by
  let S : Subgroup (Surface.Mod X.orientation {X.basepoint}) :=
    { carrier := {c | ∃ g, QuotientGroup.mk g = c ∧ (ofDiffeoGroup g).PushesForward s s}
      one_mem' := ⟨1, rfl, by rw [ofDiffeoGroup_one]; exact pushesForward_id s⟩
      mul_mem' := by
        rintro _ _ ⟨g, rfl, hg⟩ ⟨h, rfl, hh⟩
        exact ⟨g * h, rfl, by rw [ofDiffeoGroup_mul]; exact hh.comp hg⟩
      inv_mem' := by
        rintro _ ⟨g, rfl, hg⟩
        refine ⟨g⁻¹, rfl, ?_⟩
        rw [show ofDiffeoGroup g⁻¹ = (ofDiffeoGroup g).inv from ext fun _ => rfl]
        exact hg.inv }
  have hS : ∀ g, (QuotientGroup.mk g : Surface.Mod X.orientation {X.basepoint}) ∈ S →
      (ofDiffeoGroup g).PushesForward s s := by
    rintro g ⟨g', e, hg'⟩
    obtain ⟨F, hF, -⟩ := hI.existsUnique _ _ _ hg'
    exact hI.pushesForward (hI.congr (areIsotopic_ofDiffeoGroup e) hF)
  have hex : ∀ c : S, ∃ F : M s ≃ₗ[R] M s, ∀ g, QuotientGroup.mk g = c.1 →
      Ind (ofDiffeoGroup g) s s F := by
    rintro ⟨_, g, rfl, hg⟩
    obtain ⟨F, hF, -⟩ := hI.existsUnique _ _ _ hg
    exact ⟨F, fun h e => hI.congr (areIsotopic_ofDiffeoGroup e.symm) hF⟩
  choose A hA using hex
  have huniq : ∀ g (hg : QuotientGroup.mk g ∈ S) F, Ind (ofDiffeoGroup g) s s F →
      A ⟨QuotientGroup.mk g, hg⟩ = F := fun g hg F hF =>
    (hI.existsUnique _ _ _ (hS g hg)).unique (hA _ g rfl) hF
  refine ⟨S, MonoidHom.mk' A fun a b => ?_, fun g d hd => ?_⟩
  · obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective a.1
    obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective b.1
    have hab : (QuotientGroup.mk (g * h) : Surface.Mod X.orientation {X.basepoint}) = (a * b).1 := by
      show _ = a.1 * b.1
      rw [← hg, ← hh]
      rfl
    have e := huniq (g * h) (hab.symm ▸ (a * b).2) ((A b).trans (A a))
      (by rw [ofDiffeoGroup_mul]; exact hI.comp (hA b h hh) (hA a g hg))
    rw [show a * b = ⟨QuotientGroup.mk (g * h), hab.symm ▸ (a * b).2⟩ from Subtype.ext hab.symm]
    exact e
  · rw [eq_ofDiffeoGroup hd]
    exact ⟨⟨hS g, fun h => ⟨g, rfl, h⟩⟩, fun hg F hF => huniq g hg F hF⟩

end IsInducedFamily

end FloerAnalysis

end
