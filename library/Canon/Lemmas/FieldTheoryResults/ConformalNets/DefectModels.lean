/-
Defects on separable spaces.
-/
import Canon.Lemmas.ConformalNet.Dual.Boundary
import Canon.Lemmas.ConformalNet.Dual.DefectIso
import Canon.Lemmas.ConformalNet.Dual.Exchanged
import Canon.Lemmas.ConformalNet.SurjectiveDefect
import Canon.Lemmas.ConformalNet.TensorDefect
import Canon.Lemmas.VonNeumann.Transpose

/-!
# Defects on separable spaces

The algebras of a bicoloured net may be replaced by isomorphic ones, which gives an isomorphic
bicoloured net on prescribed spaces. So a constant defect has a copy on separable spaces.

## Main results

* `FieldTheoryResults.ConformalNets.exists_iso_on_algebras`: a copy on isomorphic algebras.
* `FieldTheoryResults.ConformalNets.exists_separable_constant`: separable copies of constant defects.
* `FieldTheoryResults.ConformalNets.nonempty_tensorProduct_exchanged`: tensor products of defects with the
  colours exchanged.
-/

open Set TopologicalSpace VonNeumannAlgebra TomitaTakesaki ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

variable {A B : Net}

/-- **A bicoloured net on isomorphic algebras**: isomorphisms of all its algebras with given ones
carry it to an isomorphic bicoloured net on those. -/
theorem exists_iso_on_algebras {D : BicolouredNet A B} {M : BiInterval → VonNeumannAlgCat.{0}}
    (e : ∀ I, NormalStarAlgHom (D.alg I).alg (M I).alg)
    (he : ∀ I, Function.Bijective (e I).toStarAlgHom) :
    ∃ D' : BicolouredNet A B, D'.alg = M ∧ Nonempty (DefectIso D D') := by
  choose σ hσ₁ hσ₂ using fun I => (e I).exists_inverse (he I)
  have h₁ : ∀ I x, σ I (e I x) = x := fun I x => congrArg (fun g => g x) (hσ₁ I)
  have h₂ : ∀ I y, e I (σ I y) = y := fun I y => congrArg (fun g => g y) (hσ₂ I)
  let el : ∀ I, (D.alg I).Elements →ₗ[ℂ] (M I).Elements := fun I =>
    (e I).toLinear
  let sl : ∀ I, (M I).Elements →ₗ[ℂ] (D.alg I).Elements := fun I =>
    (σ I).toLinear
  have hel : ∀ I, IsOrientedHom True (el I) := fun I =>
    IsOrientedHom.of_hom (M := D.alg I) (N := M I) (e I)
  have hsl : ∀ I, IsOrientedHom True (sl I) := fun I =>
    IsOrientedHom.of_hom (M := M I) (N := D.alg I) (σ I)
  have hsw : ∀ I x, el I (sl I x) = x := h₂
  let D' : BicolouredNet A B :=
    { alg := M
      map := fun {I J} f => el J ∘ₗ D.map f ∘ₗ sl I
      white := fun {_ I} g => el I ∘ₗ D.white g
      black := fun {_ I} g => el I ∘ₗ D.black g
      map_oriented := fun {I J} f => (hel J).comp ((D.map_oriented f).comp (hsl I)
        (r := f.IsPreserving) (iff_true _).symm.to_iff) (true_iff _).symm.to_iff
      white_oriented := fun {_ I} g => (hel I).comp (D.white_oriented g) (true_iff _).symm.to_iff
      black_oriented := fun {_ I} g => (hel I).comp (D.black_oriented g) (true_iff _).symm.to_iff
      map_injective := fun {I J} f =>
        ((he J).1.comp (D.map_injective f)).comp (Function.LeftInverse.injective (h₂ I))
      map_id := fun I x => by
        show el I (D.map _ (sl I x)) = x
        rw [D.map_id]
        exact h₂ I x
      map_comp := fun {I J K} g f x => by
        show el K (D.map _ (sl I x)) = el K (D.map g (sl J (el J (D.map f (sl I x)))))
        rw [D.map_comp, show sl J (el J (D.map f (sl I x))) = D.map f (sl I x) from h₁ J _]
      white_comp := fun g f x => congrArg (el _) (D.white_comp g f x)
      black_comp := fun g f x => congrArg (el _) (D.black_comp g f x)
      map_white := fun {_ I J} f g x => by
        show el J (D.white _ x) = el J (D.map f (sl I (el I (D.white g x))))
        rw [D.map_white, show sl I (el I (D.white g x)) = D.white g x from h₁ I _]
      map_black := fun {_ I J} f g x => by
        show el J (D.black _ x) = el J (D.map f (sl I (el I (D.black g x))))
        rw [D.map_black, show sl I (el I (D.black g x)) = D.black g x from h₁ I _] }
  exact ⟨D', rfl, ⟨{
    hom := e
    bijective := he
    natural := fun {I J} f x =>
      (congrArg (fun z => e J (D.map f z)) (h₁ I x)).symm
    natural_white := fun _ _ => rfl
    natural_black := fun _ _ => rfl }⟩⟩

/-- A tensor product of defects with the colours exchanged is that of the exchanged defects. -/
theorem nonempty_tensorProduct_exchanged {A' B' P Q : Net} {τ : Net.TensorProduct A A' P}
    {σ : Net.TensorProduct B B' Q} {D : BicolouredNet A B} {E : BicolouredNet A' B'}
    {F : BicolouredNet P Q} (π : BicolouredNet.TensorProduct τ σ D E F) :
    Nonempty (BicolouredNet.TensorProduct σ τ D.exchanged E.exchanged F.exchanged) :=
  ⟨{ iso := fun I => π.iso I.exchanged
     bijective := fun I => π.bijective I.exchanged
     map_left := fun f z x hz => π.map_left f.exchanged z x hz
     map_right := fun f z y hz => π.map_right f.exchanged z y hz
     white_left := fun g z x hz => π.black_left g.exchanged z x hz
     white_right := fun g z y hz => π.black_right g.exchanged z y hz
     black_left := fun g z x hz => π.white_left g.exchanged z x hz
     black_right := fun g z y hz => π.white_right g.exchanged z y hz }⟩

/-- A tensor product of defects read on an isomorphic bicoloured net. -/
theorem nonempty_tensorProduct_of_iso {A' B' P Q : Net} {τ : Net.TensorProduct A A' P}
    {σ : Net.TensorProduct B B' Q} {D : BicolouredNet A B} {E : BicolouredNet A' B'}
    {F F' : BicolouredNet P Q} (π : BicolouredNet.TensorProduct τ σ D E F)
    (κ : DefectIso F' F) : Nonempty (BicolouredNet.TensorProduct τ σ D E F') :=
  ⟨{ iso := fun I => (π.iso I).comp (κ.hom I)
     bijective := fun I => (π.bijective I).comp (κ.bijective I)
     map_left := fun {_ J} f z x hz =>
       (congrArg (π.iso J) (κ.natural f z)).trans (π.map_left f _ x hz)
     map_right := fun {_ J} f z y hz =>
       (congrArg (π.iso J) (κ.natural f z)).trans (π.map_right f _ y hz)
     white_left := fun {_ I} g z x hz =>
       (congrArg (π.iso I) (κ.natural_white g z)).trans (π.white_left g z x hz)
     white_right := fun {_ I} g z y hz =>
       (congrArg (π.iso I) (κ.natural_white g z)).trans (π.white_right g z y hz)
     black_left := fun {_ I} g z x hz =>
       (congrArg (π.iso I) (κ.natural_black g z)).trans (π.black_left g z x hz)
     black_right := fun {_ I} g z y hz =>
       (congrArg (π.iso I) (κ.natural_black g z)).trans (π.black_right g z y hz) }⟩

/-- Surjective maps stay surjective in an isomorphic bicoloured net. -/
theorem surjective_map_of_iso {D E : BicolouredNet A B} (α : DefectIso D E)
    {I J : BiInterval} (f : BiInterval.Emb I J) (h : Function.Surjective (D.map f)) :
    Function.Surjective (E.map f) := fun y =>
  ((α.bijective J).2 y).elim fun z hz => (h z).elim fun x hx =>
    ⟨α.hom I x, (α.natural f x).symm.trans ((congrArg (α.hom J) hx).trans hz)⟩

/-- **A constant defect has a copy on separable spaces**: when every algebra of `G` is, according
to its orientation, a copy or an opposite copy of one algebra on a separable space, `G` is
isomorphic to a bicoloured net on separable spaces. -/
theorem exists_separable_constant {G : BicolouredNet A B} (M : VonNeumannAlgCat.{0})
    [SeparableSpace M.space] {θ : ∀ I, M.Elements →ₗ[ℂ] (G.alg I).Elements}
    {θ' : ∀ I, (G.alg I).Elements →ₗ[ℂ] M.Elements}
    (hθ : ∀ I : BiInterval, IsOrientedHom (I.positive = true) (θ I))
    (h₁ : ∀ I x, θ' I (θ I x) = x) (h₂ : ∀ I x, θ I (θ' I x) = x) :
    ∃ G' : BicolouredNet A B, (∀ I, SeparableSpace (G'.alg I).space) ∧
      Nonempty (DefectIso G G') := by
  obtain ⟨j, hj⟩ := exists_conjugation M.space
  have key : ∀ I : BiInterval,
      ∃ (N : VonNeumannAlgCat.{0}) (e : NormalStarAlgHom (G.alg I).alg N.alg),
      SeparableSpace N.space ∧ Function.Bijective e.toStarAlgHom := by
    intro I
    by_cases hp : I.positive = true
    · obtain ⟨e, he₁, he₂⟩ := ((hθ I).toNormalStarAlgHom hp).exists_inverse
        ⟨Function.LeftInverse.injective (h₁ I), fun y => ⟨θ' I y, h₂ I y⟩⟩
      exact ⟨M, e, ‹_›, Function.bijective_iff_has_inverse.2
        ⟨_, fun x => congrArg (fun g => g x) he₂, fun x => congrArg (fun g => g x) he₁⟩⟩
    · obtain ⟨ψ, hψ⟩ := exists_normalStarAlgHom_of_antihom hj (θ I) (hθ I).map_one
        (hθ I).map_star ((hθ I).map_mul_rev hp) (hθ I).normal
      have hψb : Function.Bijective ψ.toStarAlgHom := by
        refine ⟨fun x y h => ?_, fun z => ⟨⟨transpose j (θ' I z).1,
          subset_generated _ ⟨(θ' I z).1, (θ' I z).2, rfl⟩⟩, (hψ _).trans ?_⟩⟩
        · have h' := congrArg (θ' I) ((hψ x).symm.trans (h.trans (hψ y)))
          rw [h₁, h₁] at h'
          refine Subtype.ext ?_
          rw [← transpose_transpose hj x.1, ← transpose_transpose hj y.1,
            show transpose j x.1 = transpose j y.1 from congrArg Subtype.val h']
        · exact (congrArg (θ I) (Subtype.ext (transpose_transpose hj _))).trans (h₂ I z)
      obtain ⟨e, he₁, he₂⟩ := ψ.exists_inverse hψb
      exact ⟨⟨M.space, generated (transpose j '' (M.alg : Set (M.space →L[ℂ] M.space)))⟩, e, ‹_›,
        Function.bijective_iff_has_inverse.2
          ⟨ψ, fun x => congrArg (fun g => g x) he₂, fun x => congrArg (fun g => g x) he₁⟩⟩
  choose N e hN he using key
  obtain ⟨G', hG', hiso⟩ := exists_iso_on_algebras e he
  exact ⟨G', fun I => by rw [hG']; exact hN I, hiso⟩

end FieldTheoryResults.ConformalNets
