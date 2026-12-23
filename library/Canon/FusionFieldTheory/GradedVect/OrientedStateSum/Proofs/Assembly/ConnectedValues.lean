/-
The value of a connected closed manifold from the looped category.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.GluedMass
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.LoopLine
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Values at connected manifolds from vectors on surfaces

Let the closed surfaces have objects in a linear category, the bordisms from and to the empty
surface arrows from and to an object whose endomorphisms are the scalars, such that a closed
manifold cut at a surface has as value the composite.  Let there be vectors of bundle classes at
the surface of every handlebody of `FusionFieldTheory.exists_handlebodyWord_gluedMass`, natural
in its diffeomorphisms, spanning the vector of the handlebody with the masses as coefficients and
read by the reversed handlebody as the classes that extend.  If the object of the two-sphere
beside its reverse is a line and the value of the three-sphere is not zero, every connected
closed manifold has the value of the gauge theory.

## Main results

* `FusionFieldTheory.value_eq_partitionFunction_of_surfaceVectors`: the value.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory BordismB FiniteGauge FiniteGauge.PrincipalBundleB Manifold3

noncomputable section

namespace FusionFieldTheory

/-- **The value of a connected manifold from vectors on surfaces.** See the module's doc. -/
theorem value_eq_partitionFunction_of_surfaceVectors {k : Type} [Field k] [CharZero k]
    (G : Type) [Group G] [Finite G] {C : Type*} [Category C] [Preadditive C] [Linear k C]
    (one : C) (hend : ∀ a : one ⟶ one, ∃ z : k, a = z • 𝟙 one) (hone : 𝟙 one ≠ 0)
    (obj : ClosedOrientedManifold 2 → C)
    (inMap : ∀ L, (ClosedOrientedManifold.empty 2 ⟶ L) → (one ⟶ obj L))
    (outMap : ∀ L, (L ⟶ ClosedOrientedManifold.empty 2) → (obj L ⟶ one))
    (value : ClosedOrientedManifold 3 → k)
    (hcut : ∀ (L : ClosedOrientedManifold 2) (M : ClosedOrientedManifold 3)
      (f : ClosedOrientedManifold.empty 2 ⟶ L) (g : L ⟶ ClosedOrientedManifold.empty 2),
      f ≫ g = Hom.mk M.toBordism → value M • 𝟙 one = inMap L f ≫ outMap L g)
    (hhandle : ∀ (g : ℕ) (L : ClosedOrientedManifold 2)
      (W : BordismB (ClosedOrientedManifold.empty 2) L),
      PathConnectedSpace W.carrier → PathConnectedSpace L.carrier →
      (∀ y, Function.Surjective (FundamentalGroup.map W.outEnd y)) →
      (∀ w, ∃ γ : Fin g → FundamentalGroup W.carrier w, ∀ (H : Type) [Group H],
        Function.Bijective fun (β : FundamentalGroup W.carrier w →* H) i => β (γ i)) →
      (∃ (D : ClosedOrientedManifold 3) (H : Set D.carrier)
          (j : W.carrier → D.toBordism.carrier), IsSmoothHandlebody g H ∧
        IsOutgoingRegion (Manifold.OverHalfSpace.orientation 3 D.orientation) H W j) →
      (∀ (M : ClosedOrientedManifold 3) (H₁ H₂ : Set M.carrier),
        IsSmoothHeegaardSplitting g H₁ H₂ →
          ∃ (φ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier) (hφ : L.orientation.Preserves L.orientation φ),
            (Hom.mk W : ClosedOrientedManifold.empty 2 ⟶ L) ≫
                (ClosedOrientedManifold.isoOfDiffeo φ hφ).hom ≫ Hom.mk W.reverse =
              Hom.mk M.toBordism) →
      ∃ (b : BundleClass G L.carrier → (one ⟶ obj L)) (c d : k),
        inMap L (Hom.mk W) = c • ∑ᶠ P ∈ extendingClasses W, (classMass P : k) • b P ∧
        (∀ P, b P ≫ outMap L (Hom.mk W.reverse) =
          Set.indicator (extendingClasses W) (fun _ => d) P • 𝟙 one) ∧
        ∀ (φ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier) (hφ : L.orientation.Preserves L.orientation φ),
          ∃ T : obj L ⟶ obj L,
            (∀ P, b P ≫ T = b (classPullback (ContinuousMap.mk φ.symm φ.symm.continuous) P)) ∧
            inMap L ((Hom.mk W : ClosedOrientedManifold.empty 2 ⟶ L) ≫
              (ClosedOrientedManifold.isoOfDiffeo φ hφ).hom) = inMap L (Hom.mk W) ≫ T)
    (hline : Nonempty (obj (ClosedOrientedManifold.sphere 2 ⊗
      (ClosedOrientedManifold.sphere 2).reverse) ≅ one))
    (hmul : value ((ClosedOrientedManifold.sphere 3).sum (ClosedOrientedManifold.sphere 3)) =
      value (ClosedOrientedManifold.sphere 3) * value (ClosedOrientedManifold.sphere 3))
    (hne : value (ClosedOrientedManifold.sphere 3) ≠ 0)
    (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] :
    value M = (FiniteGauge.partitionFunction G M.carrier : k) := by
  classical
  choose sc hsc using hend
  have huniq : ∀ {z z' : k}, z • 𝟙 one = z' • 𝟙 one → z = z' :=
    fun h => (smul_left_injective k hone) h
  have hadd : ∀ a b, sc (a + b) = sc a + sc b := fun a b => huniq (by
    rw [add_smul, ← hsc, ← hsc, ← hsc])
  have hsmul : ∀ (r : k) a, sc (r • a) = r * sc a := fun r a => huniq (by
    rw [mul_smul, ← hsc, ← hsc])
  have hcomp : ∀ a b, sc (a ≫ b) = sc a * sc b := fun a b => huniq (by
    conv_lhs => rw [← hsc, hsc a, hsc b]
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul])
  let scl : (one ⟶ one) →ₗ[k] k :=
    { toFun := sc, map_add' := hadd, map_smul' := hsmul }
  have hscl : ∀ z : k, scl (z • 𝟙 one) = z := fun z => huniq (hsc _).symm
  -- the normalisation
  obtain ⟨i⟩ := hline
  have hnorm := exists_connected_value_eq_partitionFunction G value hmul
    (fun f => sc (inMap _ f ≫ i.hom)) (fun g => sc (i.inv ≫ outMap _ g))
    (fun N f g hfg => by
      rw [← hcomp, Category.assoc, Iso.hom_inv_id_assoc]
      exact huniq ((hcut _ N f g hfg).trans (hsc _))) hne
  -- the handlebodies
  choose L W hW hfree hreg hsplit using fun g => exists_handlebodyWord_gluedMass g
  choose b c d hb hd hT using fun g => hhandle g (L g) (W g) (hW g).1 (hW g).2.1 (hW g).2.2
    (hfree g) (hreg g) fun N H₁ H₂ h => by
      obtain ⟨φ, hφ, hword, -⟩ := hsplit g N H₁ H₂ h
      exact ⟨φ, hφ, hword⟩
  refine value_eq_partitionFunction_of_handlebodyVectors value (fun g => one ⟶ obj (L g)) L W
    (fun g => scl.comp (Linear.rightComp k one (outMap (L g) (Hom.mk (W g).reverse))))
    (fun g => inMap (L g) (Hom.mk (W g))) b c d hb (fun g P => ?_) (fun g N H₁ H₂ h => ?_) hnorm M
  · change scl (b g P ≫ outMap (L g) (Hom.mk (W g).reverse)) = _
    rw [hd g P, hscl]
  · obtain ⟨φ, hφ, hword, hmass⟩ := hsplit g N H₁ H₂ h
    obtain ⟨T, hbT, hTin⟩ := hT g φ hφ
    refine ⟨ContinuousMap.mk φ.symm φ.symm.continuous, Linear.rightComp k one T, hbT, ?_,
      hmass G⟩
    change value N = scl ((inMap (L g) (Hom.mk (W g)) ≫ T) ≫ _)
    rw [← hTin, ← hcut (L g) N _ _ ((Category.assoc _ _ _).trans hword), hscl]

end FusionFieldTheory
