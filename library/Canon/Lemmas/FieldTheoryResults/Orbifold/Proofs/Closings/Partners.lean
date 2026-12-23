/-
Partners of vectors with the same closings span.
-/
import Canon.Homfly.GraphBasis.Proofs.Existence.Model
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Closings.ConnectedClosings
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Duality.ConnectedSpanning
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Duality.Separation

/-!
# Partners of vectors

Two theories of extended bordisms are given, and for every vector of the first at the model
surface of each genus a partner in the second, such that lists of vectors and of their partners
have the same closings.  Then the first theory is no bigger, as the partners pair as the vectors
do; and if the second is no bigger at the model surfaces, the partners span its spaces of connected
surfaces.

## Main results

* `FieldTheoryResults.Orbifold.finrank_le_of_closings`: the first theory is no bigger.
* `FieldTheoryResults.Orbifold.span_partners_eq_top`: the partners span.
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory MonoidalCategory BordismB BordismB.ClosedOrientedManifold Set

noncomputable section

universe v w

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] {obj obj' : BordismB.ExtendedSurface → ModuleCat.{v} k}
  {map : ∀ {S T : BordismB.ExtendedSurface}, ExtendedBordismB S T → (obj S ⟶ obj T)}
  {map' : ∀ {S T : BordismB.ExtendedSurface}, ExtendedBordismB S T → (obj' S ⟶ obj' T)}
  {μ : ∀ S T : BordismB.ExtendedSurface, obj S ⊗ obj T ≅ obj (S.sum T)}
  {unit : 𝟙_ (ModuleCat.{v} k) ≅ obj BordismB.ExtendedSurface.empty}
  {μ' : ∀ S T : BordismB.ExtendedSurface, obj' S ⊗ obj' T ≅ obj' (S.sum T)}
  {unit' : 𝟙_ (ModuleCat.{v} k) ≅ obj' BordismB.ExtendedSurface.empty}
  (H : IsPlainTheory obj (fun {_ _} W => map W) μ unit)
  (H' : IsPlainTheory obj' (fun {_ _} W => map' W) μ' unit')
  (M : ℕ → BordismB.ExtendedSurface)
  (hM : ∀ S : BordismB.ExtendedSurface, ConnectedSpace S.surface.carrier → ∃ g,
    ∃ e : (M g).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier,
      (M g).surface.orientation.Preserves S.surface.orientation e)
  (y : ∀ g, obj (M g) → obj' (M g))
  (hclose : ∀ l (W : ExtendedBordismB (listSurface (fun a : Σ g, obj (M g) => M a.1) l)
      BordismB.ExtendedSurface.empty),
    (closing map map' (unit := unit) (unit' := unit') W
        (pairList μ unit μ' unit' (fun a : Σ g, obj (M g) => M a.1)
          (fun a => (a.2, y a.1 a.2)) l)).1 =
      (closing map map' (unit := unit) (unit' := unit') W
        (pairList μ unit μ' unit' (fun a : Σ g, obj (M g) => M a.1)
          (fun a => (a.2, y a.1 a.2)) l)).2)

include H hM in
/-- All products of vectors at model surfaces reach every surface. -/
theorem span_lists_eq_top (S : BordismB.ExtendedSurface) :
    Submodule.span k (range fun q : Σ l, ExtendedBordismB
        (listSurface (fun a : Σ g, obj (M g) => M a.1) l) S =>
      (map q.2).hom (pairList μ unit μ' unit' (fun a : Σ g, obj (M g) => M a.1)
        (fun a => (a.2, y a.1 a.2)) q.1).1) = ⊤ := by
  let A := fun a : Σ g, obj (M g) => M a.1
  let P := pairList μ unit μ' unit' A fun a => (a.2, y a.1 a.2)
  refine H.span_eq_top_of_connected (listSurface A) (fun l => (P l).1) (fun l l' => ?_) ?_
    (fun T hT => ?_) S
  · exact ⟨.mul l l', trivialCylinder _,
      congrArg (fun F => (ModuleCat.Hom.hom F) (P (.mul l l')).1) (H.map_cylinder _)⟩
  · exact ⟨.of none, trivialCylinder _,
      congrArg (fun F => (ModuleCat.Hom.hom F) (P (.of none)).1) (H.map_cylinder _)⟩
  · obtain ⟨g, e, he⟩ := hM T hT
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨x, rfl⟩ := H.surjective_mappingCylinder e he z
    exact Submodule.subset_span ⟨⟨.of (some ⟨g, x⟩), ExtendedBordismB.mappingCylinder e he⟩, rfl⟩

include H H' hM hclose

omit hM in
/-- Images of lists and of their partners have the same numbers when another list is glued on. -/
theorem closing_map_eq {S : BordismB.ExtendedSurface}
    (q : Σ l, ExtendedBordismB (listSurface (fun a : Σ g, obj (M g) => M a.1) l) S) (l')
    (W : ExtendedBordismB (S.sum (listSurface (fun a : Σ g, obj (M g) => M a.1) l'))
      BordismB.ExtendedSurface.empty) :
    unit.inv.hom ((map W).hom ((μ _ _).hom.hom
        ((map q.2).hom (pairList μ unit μ' unit' (fun a : Σ g, obj (M g) => M a.1)
            (fun a => (a.2, y a.1 a.2)) q.1).1 ⊗ₜ[k]
          (pairList μ unit μ' unit' (fun a : Σ g, obj (M g) => M a.1)
            (fun a => (a.2, y a.1 a.2)) l').1))) =
      unit'.inv.hom ((map' W).hom ((μ' _ _).hom.hom
        ((map' q.2).hom (pairList μ unit μ' unit' (fun a : Σ g, obj (M g) => M a.1)
            (fun a => (a.2, y a.1 a.2)) q.1).2 ⊗ₜ[k]
          (pairList μ unit μ' unit' (fun a : Σ g, obj (M g) => M a.1)
            (fun a => (a.2, y a.1 a.2)) l').2))) := by
  obtain ⟨l, W₁⟩ := q
  let A := fun a : Σ g, obj (M g) => M a.1
  let P := pairList μ unit μ' unit' A fun a => (a.2, y a.1 a.2)
  let pre := W₁.sum (trivialCylinder (listSurface A l'))
  obtain ⟨X, j₁, j₂, hX⟩ := exists_isGluing pre.toBordismB W.toBordismB
  let Y : ExtendedBordismB (listSurface A (.mul l l')) BordismB.ExtendedSurface.empty :=
    ⟨X, pre.weight + W.weight - weightShift pre.toBordismB W.toBordismB⟩
  have hmk := (Hom.mk_comp_mk_eq_of_isGluing hX).symm
  have e : (μ _ _).hom ≫ map Y = (map W₁ ⊗ₘ 𝟙 _) ≫ (μ _ _).hom ≫ map W := by
    rw [H.map_of_comp pre W Y hmk rfl, ← Category.assoc, H.map_sum, H.map_cylinder,
      Category.assoc]
  have e' : (μ' _ _).hom ≫ map' Y = (map' W₁ ⊗ₘ 𝟙 _) ≫ (μ' _ _).hom ≫ map' W := by
    rw [H'.map_of_comp pre W Y hmk rfl, ← Category.assoc, H'.map_sum, H'.map_cylinder,
      Category.assoc]
  have h : unit.inv.hom ((map Y).hom ((μ _ _).hom.hom ((P l).1 ⊗ₜ[k] (P l').1))) =
      unit'.inv.hom ((map' Y).hom ((μ' _ _).hom.hom ((P l).2 ⊗ₜ[k] (P l').2))) :=
    hclose (.mul l l') Y
  have e₁ := congrArg (fun f => unit.inv.hom (ModuleCat.Hom.hom f ((P l).1 ⊗ₜ[k] (P l').1))) e
  have e₂ := congrArg (fun f => unit'.inv.hom (ModuleCat.Hom.hom f ((P l).2 ⊗ₜ[k] (P l').2))) e'
  exact e₁.symm.trans (h.trans e₂)

/-- **A theory whose vectors have partners with the same closings is no bigger.** -/
theorem finrank_le_of_closings (S : BordismB.ExtendedSurface) :
    Module.finrank k (obj S) ≤ Module.finrank k (obj' S) := by
  obtain ⟨m', hm'⟩ := exists_rank_eq_number k S
  have := (hm' H').1
  let A := fun a : Σ g, obj (M g) => M a.1
  let P := pairList μ unit μ' unit' A fun a => (a.2, y a.1 a.2)
  let Q := Σ l, ExtendedBordismB (listSurface A l) S
  let F : (Q →₀ k) →ₗ[k] obj S :=
    Finsupp.linearCombination k fun q : Q => (map q.2).hom (P q.1).1
  let F' : (Q →₀ k) →ₗ[k] obj' S :=
    Finsupp.linearCombination k fun q : Q => (map' q.2).hom (P q.1).2
  have hF : Function.Surjective F := LinearMap.range_eq_top.1
    ((Finsupp.range_linearCombination k).trans (span_lists_eq_top H M hM y S))
  have hker : LinearMap.ker F' ≤ LinearMap.ker F := fun c hc => by
    refine H.eq_zero_of_span (listSurface A) (fun l => (P l).1)
      (span_lists_eq_top H M hM y) _ fun l W => ?_
    let L : obj S →ₗ[k] k := unit.inv.hom ∘ₗ (map W).hom ∘ₗ (μ _ _).hom.hom ∘ₗ
      (TensorProduct.mk k _ _).flip (P l).1
    let L' : obj' S →ₗ[k] k := unit'.inv.hom ∘ₗ (map' W).hom ∘ₗ (μ' _ _).hom.hom ∘ₗ
      (TensorProduct.mk k _ _).flip (P l).2
    have hLL : L ∘ₗ F = L' ∘ₗ F' := Finsupp.lhom_ext' fun q => LinearMap.ext_ring (by
      show L (F (Finsupp.single q 1)) = L' (F' (Finsupp.single q 1))
      simp only [F, F', Finsupp.linearCombination_single, one_smul]
      exact closing_map_eq H H' M y hclose q l W)
    refine (LinearMap.congr_fun hLL c).trans ?_
    show L' (F' c) = 0
    rw [LinearMap.mem_ker.1 hc, map_zero]
  let q := (LinearMap.ker F').liftQ F hker
  have hq : Function.Surjective q := fun z => by
    obtain ⟨c, rfl⟩ := hF z
    exact ⟨Submodule.Quotient.mk c, rfl⟩
  exact (LinearMap.finrank_le_finrank_of_surjective
    (f := q ∘ₗ F'.quotKerEquivRange.symm.toLinearMap)
    (hq.comp F'.quotKerEquivRange.symm.surjective)).trans (Submodule.finrank_le _)

/-- **Partners with the same closings span** when the second theory is no bigger at the model
surfaces. -/
theorem span_partners_eq_top
    (hdim : ∀ g, Module.finrank k (obj' (M g)) ≤ Module.finrank k (obj (M g)))
    (S : BordismB.ExtendedSurface) (hS : ConnectedSpace S.surface.carrier) :
    Submodule.span k (range fun q : Σ a : Σ g, obj (M g), ExtendedBordismB (M a.1) S =>
      (map' q.2).hom (y q.1.1 q.1.2)) = ⊤ := by
  let A := fun a : Σ g, obj (M g) => M a.1
  let P := pairList μ unit μ' unit' A fun a => (a.2, y a.1 a.2)
  obtain ⟨g, e, he⟩ := hM S hS
  -- the partners of a basis are independent, and there are enough of them
  obtain ⟨m, hm⟩ := exists_rank_eq_number k (M g)
  have hfin := (hm H).1
  have hfin' := (hm H').1
  let b := Module.finBasis k (obj (M g))
  have hind : LinearIndependent k fun i => y g (b i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have ha : ∑ i, c i • b i = (0 : obj (M g)) := by
      refine H.eq_zero_of_span (listSurface A) (fun l => (P l).1)
        (span_lists_eq_top H M hM y) _ fun l W => ?_
      let L : obj (M g) →ₗ[k] k := unit.inv.hom ∘ₗ (map W).hom ∘ₗ (μ _ _).hom.hom ∘ₗ
        (TensorProduct.mk k _ _).flip (P l).1
      let L' : obj' (M g) →ₗ[k] k := unit'.inv.hom ∘ₗ (map' W).hom ∘ₗ (μ' _ _).hom.hom ∘ₗ
        (TensorProduct.mk k _ _).flip (P l).2
      have hLL : ∀ i, L (b i) = L' (y g (b i)) := fun i =>
        hclose (.mul (.of (some ⟨g, b i⟩)) l) W
      show L (∑ i, c i • b i) = 0
      simp only [map_sum, map_smul, hLL]
      rw [← map_zero L', ← hc]
      simp only [map_sum, map_smul]
    exact fun i => Fintype.linearIndependent_iff.1 b.linearIndependent c ha i
  have hcard : Fintype.card (Fin (Module.finrank k (obj (M g)))) =
      Module.finrank k (obj' (M g)) := (Fintype.card_fin _).trans
    (le_antisymm (finrank_le_of_closings H H' M hM y hclose (M g)) (hdim g))
  have htop : Submodule.span k (range fun x => y g x) = ⊤ := by
    refine eq_top_mono (Submodule.span_mono ?_) (hind.span_eq_top_of_card_eq_finrank' hcard)
    rintro _ ⟨i, rfl⟩
    exact ⟨b i, rfl⟩
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨x, rfl⟩ := H'.surjective_mappingCylinder e he z
  have hx : (map' (ExtendedBordismB.mappingCylinder e he)).hom x ∈
      (Submodule.span k (range fun x => y g x)).map
        (map' (ExtendedBordismB.mappingCylinder e he)).hom :=
    Submodule.mem_map_of_mem (htop ▸ Submodule.mem_top)
  rw [Submodule.map_span] at hx
  refine Submodule.span_mono ?_ hx
  rintro _ ⟨_, ⟨x', rfl⟩, rfl⟩
  exact ⟨⟨⟨g, x'⟩, ExtendedBordismB.mappingCylinder e he⟩, rfl⟩

end FieldTheoryResults.Orbifold

end
