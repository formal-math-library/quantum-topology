import Canon.Lemmas.AlgebraicTopology.RelativeForget
import Canon.Lemmas.CGP.TripleDiffeomorphism

/-!
# Diffeomorphisms of triples and the values of the classes on loops

A class of `H¹(M ∖ T; G)` is determined by its values on the loops in the complement of `T`.  So a
diffeomorphism of triples is an orientation-preserving diffeomorphism that carries the graph onto
the graph and keeps the values of the classes on loops.

## Main results

* `CGP.isTripleDiffeomorphism_iff_evalLoop`.
-/

open CategoryTheory Set AlgebraicTopology
open scoped Manifold ContDiff

namespace AlgebraicTopology

universe u v w

/-- **A first cohomology class is determined by its values on loops.** -/
theorem singularCohomologyB.eq_of_evalLoop_paths_eq {R : Type w} [CommRing R] {X : Type u}
    [TopologicalSpace X] {A : Type v} [AddCommGroup A] [Module R A]
    {a b : singularCohomologyB R X A 1}
    (h : ∀ (x : X) (γ : Path x x), evalLoop R A γ a = evalLoop R A γ b) : a = b := by
  have hs := relativeCohomology.forget_surjective R A (∅ : Set X) fun x => (notMem_empty _ x.2).elim
  obtain ⟨a, rfl⟩ := hs a
  obtain ⟨b, rfl⟩ := hs b
  refine congrArg _ (relativeCohomology.eq_of_evalLoop_eq R A ∅
    (fun x hx => (notMem_empty x hx).elim) a b fun x γ => ?_)
  rw [← singularCohomologyB.evalLoop_forget, ← singularCohomologyB.evalLoop_forget, h]

end AlgebraicTopology

namespace CGP

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type u} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}
  {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {G : Type*}
  [AddCommGroup G]

/-- **Diffeomorphisms of triples through the values of the classes.**  A diffeomorphism `f` is one
of triples from `(M, T, ω)` to `(M', T', ω')` exactly when it preserves orientation, carries `T`
onto `T'` as coloured ribbon graphs, and `ω'` takes on the image of every loop in the complement
of `T` the value of `ω` on the loop. -/
theorem isTripleDiffeomorphism_iff_evalLoop (f : M ≃ₘ^∞⟮I, I'⟯ M')
    (T : RibbonGraphB.InManifold C o) (w : singularCohomologyB ℤ ↥(T.support)ᶜ G 1)
    (T' : RibbonGraphB.InManifold C o') (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ G 1) :
    IsTripleDiffeomorphism f T w T' w' ↔
      (∀ p, o.PreservesAt o' f p) ∧ T.Carries f T' ∧
        ∀ (x : ↥(T.support)ᶜ) (γ : Path x x) (x' : ↥(T'.support)ᶜ) (γ' : Path x' x'),
          (∀ t, (γ' t : M') = f (γ t)) →
            singularCohomologyB.evalLoop ℤ G γ' w' = singularCohomologyB.evalLoop ℤ G γ w := by
  refine and_congr_right fun _ => and_congr_right fun hC => ?_
  have hm : MapsTo f (T.support)ᶜ (T'.support)ᶜ := fun x hx hx' => by
    rw [← hC.image_support] at hx'
    obtain ⟨y, hy, h⟩ := hx'
    exact hx (f.injective h ▸ hy)
  let F : C(↥(T.support)ᶜ, ↥(T'.support)ᶜ) :=
    ⟨hm.restrict f _ _, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  constructor
  · rintro ⟨_, rfl⟩ x γ x' γ' h
    obtain rfl : F x = x' := Subtype.ext (show f x = x' by simpa using (h 0).symm)
    obtain rfl : γ' = γ.map F.continuous := Path.ext (funext fun t => Subtype.ext (h t))
    exact (singularCohomologyB.evalLoop_map F γ w').symm
  · intro h
    refine ⟨hm, singularCohomologyB.eq_of_evalLoop_paths_eq fun x γ => ?_⟩
    exact (singularCohomologyB.evalLoop_map F γ w').trans
      (h x γ (F x) (γ.map F.continuous) fun _ => rfl)

end CGP
