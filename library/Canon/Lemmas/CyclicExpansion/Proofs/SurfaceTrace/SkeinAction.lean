/-
The action of the skein algebra of a surface with a coloured point on its vector space.
-/
import Canon.Bridge.Proofs.QuantumRep.PuncturedOperator
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.ColouredSurface

/-!
# The skein algebra of a surface with coloured points and its vector space

The skein algebra of a surface without finitely many points acts on the vector space of the surface
with banded points at them by all endomorphisms, and only the relations of the operator space act by
zero.  A diffeomorphism acts on the skeins by the conjugation with the operators of its mapping
class.

## Main results

* `FurtherNotions.PointAction.exists_skeinAlgHom`
-/

open scoped Manifold ContDiff
open BordismB Function FurtherNotions.MarkedPoints Set Skein StatementNotions WRT

noncomputable section

namespace QuantumRep

variable {S : Type*} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

/-- The skein algebra of a surface without finitely many points of one colour maps onto the operator
algebra of the coloured surface, the relations of the operator space go to zero, and diffeomorphisms
act as their mapping classes. -/
theorem exists_operatorAlgHom (o : Manifold.Orientation (𝓡 2) S) (A : ℂˣ) {P : Finset S}
    {C : Set S} (hC : C = (P : Set S)) (c : ConnectedComponents ((𝓡 2).boundary S) → ℕ)
    (n : Canon.QuantumRep.suTwoColours (orderOf (A ^ 4))) :
    ∃ π : SkeinAlgebra (o.restrictOpens (punctured C)) ℂ A →ₐ[ℂ]
        Canon.QuantumRep.ColouredOperatorAlgebra o.toOther ℂ A (P := P) (fun _ => n),
      Surjective π ∧
      (∀ x ∈ relations (thickenedOrientation (o.restrictOpens (punctured C))) A c
        (fun _ => (n : ℕ)), π x = 0) ∧
      ∀ (f : Surface.diffeoGroup o C) (f' : Canon.markedDiffeomorphismGroup o.toOther (P : Set S)),
        (∀ x, (f' : S ≃ₜ S) x = (f : S ≃ₜ S) x) → ∀ x,
          π (SkeinModule.map _ _ ℂ A (thickenedHomeo (f : S ≃ₜ S) f.2.2) x) =
            Canon.colouredQuantumRepresentation o.toOther ℂ A (fun _ => n)
              ⟨Canon.MappingClassGroup.mk _ _ f', fun _ => rfl⟩ (π x) := by
  subst hC
  refine ⟨puncturedOperatorMap o A P fun _ => (n : ℕ), puncturedOperatorMap_surjective o A P _,
    fun x hx => puncturedOperatorMap_eq_zero_of_mem_relations o A P c _ hx, fun f f' hf x => ?_⟩
  obtain rfl : f' = Surface.diffeoGroupEquivOther o (P : Set S) f :=
    Subtype.ext (Homeomorph.ext fun x => hf x)
  obtain ⟨y, hy, hy'⟩ := exists_puncturedOperatorMap_eq o A P (fun _ => (n : ℕ)) f x
  rw [hy', hy]
  exact (Canon.colouredQuantumRepresentation_apply o.toOther ℂ A (fun _ => n)
    ⟨Canon.MappingClassGroup.mk _ _ (Surface.diffeoGroupEquivOther o (P : Set S) f),
      fun _ => rfl⟩ y).symm

end QuantumRep

namespace FurtherNotions.PointAction

open QuantumRep (punctured thickenedHomeo)

variable {S : ExtendedSurface} [ConnectedSpace S.surface.carrier] {P : BandedPoints S} {p : ℕ}
  {A : ℂˣ}

/-- **The skein algebra acts by all endomorphisms.**  The skeins of the thickened surface without
the points `C` act on the vector space of a connected surface with banded points at `C` by all
endomorphisms, and only the relations of the operator space act by zero.  Diffeomorphisms in one
mapping class act on the skeins as conjugation by the operators of this class. -/
theorem exists_skeinAlgHom (hp : 3 ≤ p) (hA : orderOf A = 2 * p) {C : Set S.surface.carrier}
    (hC : markedPoints P = C) (hne : C.Nonempty) (hdp : ∀ i, P.colour i ∈ theoryColours p)
    (c : ConnectedComponents ((𝓡 2).boundary S.surface.carrier) → ℕ) {d : S.surface.carrier → ℕ}
    (hd : ∀ i, d (P.interval i 0) = P.colour i) :
    ∃ m : SkeinAlgebra (S.surface.orientation.restrictOpens (punctured C)) ℂ A →ₐ[ℂ]
        Module.End ℂ (PointStateSpace p A P),
      Surjective m ∧
      (∀ x, m x = 0 → x ∈ QuantumRep.relations
        (thickenedOrientation (S.surface.orientation.restrictOpens (punctured C))) A c d) ∧
      ∀ (f₀ f : Surface.diffeoGroup S.surface.orientation C) (g : PreservingDiffeo P),
        (QuotientGroup.mk f₀ : Surface.Mod S.surface.orientation C) = QuotientGroup.mk f →
        (∀ x, g.1.1 x = (f : S.surface.carrier ≃ₜ S.surface.carrier) x) →
        ∀ ρ, IsRibbonQuantumRepresentation p A P ρ → ∀ (n : ℤ) x,
          m (SkeinModule.map _ _ ℂ A
            (thickenedHomeo (f₀ : S.surface.carrier ≃ₜ S.surface.carrier) f₀.2.2) x) =
              (ρ (RibbonClass.mk g, n)).conj (m x) := by
  subst hC
  have h4 : p = 4 → ∀ i, P.colour i ≤ 1 := fun h i => by
    have h2 : theoryColours p = QuantumRep.colours (p / 2) := if_pos (h.symm ▸ by decide)
    have h3 := QuantumRep.mem_colours.1 (h2.le (hdp i))
    omega
  have : Nonempty (Fin P.count) := ⟨hne.some_mem.choose⟩
  have hrel := relations_le_ker_markedMap hp hA hne h4 c hd
  refine ⟨AlgHom.ofLinearMap (markedMap P hp hA) (markedMap_one P hp hA) (markedMap_mul P hp hA),
    surjective_markedMap hp hA hdp,
    fun x hx => JointFaithful.ker_markedMap_le hp hA hne c hd hdp hx,
    fun f₀ f g hff hgf ρ hρ n x => ?_⟩
  have h := QuantumRep.skeinMap_eq_of_smoothIsotopicThrough f₀.2 f.2
    (Surface.Mod.mk_eq_mk_iff.1 hff) A
  exact (congrArg (markedMap P hp hA) (LinearMap.congr_fun h x)).trans
    (markedMap_map_thickenedHomeo hp hA hρ f g hgf n x)

end FurtherNotions.PointAction
