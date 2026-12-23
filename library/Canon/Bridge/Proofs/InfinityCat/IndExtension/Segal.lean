import Canon.Bridge.Proofs.InfinityCat.IndExtension.Product
import Canon.InfinityCat.FibrewiseIndCompletion
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# A fibrewise Ind-completion of a symmetric monoidal infinity-category is one

Let `i` exhibit `q` as the fibrewise Ind-completion of a symmetric monoidal `p`.  The functors
associated to the maps `ρ^i` preserve filtered colimits, and restricted to the fibre of `p` their
product is the Segal equivalence of `p` followed by a product of Ind-completions.  A functor
between Ind-completions that extends an equivalence in this way is an equivalence, so `q` is
symmetric monoidal and `i` is a symmetric monoidal functor.

See more: Lurie, *Higher algebra*, Proposition 4.8.1.3 and Corollary 4.8.1.14.

## Main results

* `InfinityCat.IsFibrewiseIndCompletion.isSymmetricMonoidal`: the Segal condition.
* `InfinityCat.IsFibrewiseIndCompletion.isSymMonFunctor`: the comparison is symmetric monoidal.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Cardinal Limits
open SSet hiding Homotopy

namespace InfinityCat

/-- An Ind-completion composed after an equivalence is fully faithful with compact values that
generate. -/
theorem IsIndCompletion.generators_equivalence_comp {A B D : SSet.{u}} {j : B ⟶ D}
    (hj : IsIndCompletion.{w} j) [Quasicategory A] [Quasicategory B] [Quasicategory D] {e : A ⟶ B}
    (he : IsEquivalence e) :
    IsFullyFaithful (e ≫ j) ∧ (∀ a, SSet.IsCardinalCompact.{w} ℵ₀ ((e ≫ j).app _ a)) ∧
      GeneratesUnderFilteredColimits.{w} (Set.range fun a => (e ≫ j).app (op ⦋0⦌) a) := by
  obtain ⟨_, _, -, hff, hcpt, hgen⟩ := hj
  refine ⟨isFullyFaithful_iff_isHomEquivalence.2
    ((isFullyFaithful_iff_isHomEquivalence.1 he.isFullyFaithful).comp
      (isFullyFaithful_iff_isHomEquivalence.1 (isFullyFaithful_iff.2 hff))), fun a => hcpt _,
        fun P hP hcl x => ?_⟩
  refine hgen P (fun b => ?_) hcl x
  obtain ⟨-, -, G, -, h₂⟩ := he
  obtain ⟨i⟩ := vertexIso_app_of_areNaturallyEquivalent h₂ b
  exact of_vertexIso_of_closed hcl (nonempty_hoIso_map j ⟨i⟩) (hP _ ⟨G.app _ b, rfl⟩)

variable {X Z : SSet.{u}} {p : X ⟶ NFin.{u}} {q : Z ⟶ NFin.{u}} {i : X ⟶ Z}

/-- The comparison of a fibrewise Ind-completion over pointed finite sets is a symmetric monoidal
functor. -/
theorem IsFibrewiseIndCompletion.isSymMonFunctor (hi : IsFibrewiseIndCompletion.{w} p q i) :
    IsSymMonFunctor p q i :=
  ⟨hi.2.2.2.1.choose, hi.2.2.1⟩

/-- A fibrewise Ind-completion of a symmetric monoidal infinity-category is one. -/
theorem IsFibrewiseIndCompletion.isSymmetricMonoidal (hi : IsFibrewiseIndCompletion.{w} p q i)
    (hp : IsSymmetricMonoidal p) : IsSymmetricMonoidal q := by
  obtain ⟨hpc, hqc, hcc, ⟨h, hind⟩, hpres⟩ := hi
  refine ⟨hqc, fun n => ?_⟩
  obtain ⟨F, hF, hFe⟩ := hp.segal n
  choose G hG using fun j : Fin n =>
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hqc (NFin.rho.{u} n j)
  refine ⟨G, hG, ?_⟩
  have hQX : ∀ k, Quasicategory (fibre p (NFin.pt.{u} k) : SSet.{u}) := fun k => (hind _).choose
  have hQZ : ∀ k, Quasicategory (fibre q (NFin.pt.{u} k) : SSet.{u}) := fun k =>
    (hind _).choose_spec.choose
  have := fun _ : Fin n => hQX 1
  have := fun _ : Fin n => hQZ 1
  let i₁ := fun _ : Fin n => fibreMap i h (NFin.pt.{u} 1)
  have hprod : IsIndCompletion.{w} (Limits.Pi.map i₁) :=
    IsIndCompletion.fan (productIsProduct _) (productIsProduct _) (fun _ => hind (NFin.pt 1))
      fun j => Pi.map_π i₁ j
  have hres : AreNaturallyEquivalent (fibreMap i h (NFin.pt n) ≫ Pi.lift G)
      (Pi.lift F ≫ Limits.Pi.map i₁) := by
    have e₁ : fibreMap i h (NFin.pt n) ≫ Pi.lift G =
        Pi.lift fun j => fibreMap i h (NFin.pt n) ≫ G j := Pi.hom_ext _ _ fun j => by simp
    have e₂ : Pi.lift F ≫ Limits.Pi.map i₁ = Pi.lift fun j => F j ≫ i₁ j :=
      Pi.hom_ext _ _ fun j => by simp
    rw [e₁, e₂]
    exact AreNaturallyEquivalent.pi_lift fun j =>
      IsAssociatedFunctor.areNaturallyEquivalent_fibreMap hqc i h hcc (hF j) (hG j)
  have hext : PreservesFilteredColimits.{w} (Pi.lift G) :=
    preservesFilteredColimits_fan_lift (productIsProduct _) fun j => by
      rw [show Pi.lift G ≫ (Fan.mk _ (Pi.π _)).proj j = G j from Pi.lift_π _ j]
      exact hpres _ _ _ _ (hG j)
  obtain ⟨_, _, hcol, hff, hcpt, hgen⟩ := hind (NFin.pt n)
  refine (isEquivalence_iff_of_isFilteredExtension (fun K hK hfil d => hcol K hK d hfil)
    (isFullyFaithful_iff.2 hff) hcpt
    (fun P hP hcl x => hgen P (fun a => hP _ ⟨a, rfl⟩) hcl x) ⟨hext, hres⟩).2 ?_
  exact hprod.generators_equivalence_comp hFe

end InfinityCat
