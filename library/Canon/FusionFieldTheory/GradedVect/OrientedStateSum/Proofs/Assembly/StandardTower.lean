/-
The clause of the handlebodies from the two chains of the tower.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.HandleClause
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SlabZero

/-!
# The standard tower

Let the images of the chain of the tower and of the reversed chain in a linear category be given,
with the objects of the two at each level isomorphic and unit objects at the empty ends.  The
chains give the towers of morphisms of the clause of the handlebodies: the vector of the bordism
is the long side of the first, the covector that of the second, and these compose through every
level.  So the clause follows from the equations of the steps at the vectors of the tuples, a
non-zero vector of the sphere and, for each colour with a meridian that is not contracted, a
step that takes its vector to zero and through which the covector of the bordism factors; such a
step may come from a tower in which that meridian is cut first.

## Main definitions and results

* `FusionFieldTheory.Handles.Tower.levelIndex`: the place of a level in the chain.
* `FusionFieldTheory.exists_handleVectors_of_chains`: **the clause from the two chains.**
-/

open scoped Manifold ContDiff
open CategoryTheory BordismB FiniteGauge FiniteGauge.PrincipalBundleB Manifold3 Topology
open Surface.StandardModel (carrier radius)

noncomputable section

namespace FusionFieldTheory

namespace Handles.Tower

/-- The place of the level `j` in the chain of the tower of genus `g`, whose first vertex is
empty; the levels beyond the last are the last. -/
def levelIndex (g j : ℕ) : Fin (g + 2) :=
  ⟨min j g + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (min_le_right j g))⟩

/-- The places of the levels increase. -/
theorem levelIndex_mono (g : ℕ) : Monotone (levelIndex g) := fun _ _ h =>
  Nat.succ_le_succ (min_le_min_right g h)

/-- The places of the levels in the reversed chain decrease. -/
theorem rev_levelIndex_le (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    (levelIndex g j).rev ≤ (levelIndex g i).rev :=
  Fin.rev_le_rev.2 (levelIndex_mono g h)

end Handles.Tower

open Handles.Tower (levelIndex levelIndex_mono rev_levelIndex_le)

variable {G : Type} [Group G] {B : Type} [TopologicalSpace B] {g : ℕ}

/-- **The clause of the handlebodies from the two chains.** See the module's doc. -/
theorem exists_handleVectors_of_chains [Fintype G] {k : Type} [Field k] [CharZero k]
    {C : Type*} [Category C] [Preadditive C] [Linear k C] {one : C}
    (obj : ClosedOrientedManifold 2 → C)
    (inMap : ∀ L, (ClosedOrientedManifold.empty 2 ⟶ L) → (one ⟶ obj L))
    (outMap : ∀ L, (L ⟶ ClosedOrientedManifold.empty 2) → (obj L ⟶ one))
    {L : ClosedOrientedManifold 2} (W : BordismB (ClosedOrientedManifold.empty 2) L)
    (e : smoothHandlebody g ≃ₜ W.carrier) (s : carrier g ≃ₜ L.carrier)
    (hs : ∀ q, W.outEnd (s q) = e (Handles.carrierIncl g q))
    {b₀ : B} (E : PrincipalBundleB G B) [Nonempty E.TotalSpace]
    (hE : ∀ (m : ℕ) (w : E.TotalSpace), Subsingleton (HomotopyGroup.Pi m E.TotalSpace w))
    (e₀ : E.proj ⁻¹' {b₀}) (ℓ : G → Path b₀ b₀)
    (hℓ : ∀ u, E.holonomy e₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (ℓ u))) = u)
    {a₀ : ℝ} (ha : 0 < a₀) (har : a₀ < radius g) (r : Fin g → ℝ) (hr : ∀ i, |r i| ≤ radius g)
    (hend : ∀ f : one ⟶ one, ∃ c : k, f = c • 𝟙 one)
    {D : Type*} [Category D] (V : D ⥤ C)
    (x : Fin (g + 2) → D) (a : ∀ i j, i ≤ j → (x i ⟶ x j))
    (hcomp : ∀ i j l (hij : i ≤ j) (hjl : j ≤ l), a i j hij ≫ a j l hjl = a i l (hij.trans hjl))
    (y : Fin (g + 2) → D) (a' : ∀ i j, i ≤ j → (y i ⟶ y j))
    (hcomp' : ∀ i j l (hij : i ≤ j) (hjl : j ≤ l),
      a' i j hij ≫ a' j l hjl = a' i l (hij.trans hjl))
    (i₀ : V.obj (x 0) ≅ one) (i₁ : V.obj (y (Fin.last (g + 1))) ≅ one)
    (κ : ∀ j, V.obj (y (levelIndex g j).rev) ≅ V.obj (x (levelIndex g j)))
    (b : ∀ j, (Fin j → G) → (one ⟶ V.obj (x (levelIndex g j))))
    (bStd : BundleClass G (carrier g) → (one ⟶ V.obj (x (levelIndex g g))))
    (hb : ∀ z : Fin g → G, b g z =
      bStd (classPullback ((Handles.handleColour ha har (ℓ ∘ z)).comp
        (Handles.carrierIncl g)) ⟦E⟧))
    (iS : V.obj (x (levelIndex g 0)) ≅ one) (hne : b 0 Fin.elim0 ≠ 0)
    (hustep : ∀ j < g, ∃ c : k, ∀ z,
      b j z ≫ V.map (a _ _ (levelIndex_mono g j.le_succ)) = c • ∑ u, b (j + 1) (Fin.snoc z u))
    (hwstep : ∀ j < g, ∃ c : k, ∀ z,
      b (j + 1) z ≫ (κ (j + 1)).inv ≫ V.map (a' _ _ (rev_levelIndex_le g j.le_succ)) ≫
        (κ j).hom = c • b j (Fin.init z))
    (T₀ : V.obj (x (levelIndex g g)) ≅ obj L) (bL : BundleClass G L.carrier → (one ⟶ obj L))
    (hbL : ∀ P, bStd P ≫ T₀.hom = bL (classPullback (s.symm : C(L.carrier, carrier g)) P))
    (hin : ∃ c : k, inMap L (Hom.mk W) =
      c • ((i₀.inv ≫ V.map (a 0 (levelIndex g g) (Fin.zero_le _))) ≫ T₀.hom))
    (hout : ∃ c : k, T₀.hom ≫ outMap L (Hom.mk W.reverse) =
      c • ((κ g).inv ≫ V.map (a' _ _ (Fin.le_last (levelIndex g g).rev)) ≫ i₁.hom))
    (hzero : ∀ (f : C(carrier g, B)) (i : Fin g),
      ¬((Handles.meridian i (hr i)).map f.continuous).Homotopic (Path.refl _) →
      ∃ (c : k) (X : C) (w' : V.obj (x (levelIndex g g)) ⟶ X) (p' : X ⟶ one),
        T₀.hom ≫ outMap L (Hom.mk W.reverse) = c • (w' ≫ p') ∧
          bStd (classPullback f ⟦E⟧) ≫ w' = 0)
    (hT : ∀ (φ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier) (hφ : L.orientation.Preserves L.orientation φ),
      ∃ T : obj L ⟶ obj L,
        (∀ P, bL P ≫ T = bL (classPullback (ContinuousMap.mk φ.symm φ.symm.continuous) P)) ∧
        inMap L ((Hom.mk W : ClosedOrientedManifold.empty 2 ⟶ L) ≫
          (ClosedOrientedManifold.isoOfDiffeo φ hφ).hom) = inMap L (Hom.mk W) ≫ T) :
    ∃ (b : BundleClass G L.carrier → (one ⟶ obj L)) (c d : k),
      inMap L (Hom.mk W) = c • ∑ᶠ P ∈ extendingClasses W, (classMass P : k) • b P ∧
      (∀ P, b P ≫ outMap L (Hom.mk W.reverse) =
        Set.indicator (extendingClasses W) (fun _ => d) P • 𝟙 one) ∧
      ∀ (φ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier) (hφ : L.orientation.Preserves L.orientation φ),
        ∃ T : obj L ⟶ obj L,
          (∀ P, b P ≫ T = b (classPullback (ContinuousMap.mk φ.symm φ.symm.continuous) P)) ∧
          inMap L ((Hom.mk W : ClosedOrientedManifold.empty 2 ⟶ L) ≫
            (ClosedOrientedManifold.isoOfDiffeo φ hφ).hom) = inMap L (Hom.mk W) ≫ T := by
  refine exists_handleVectors obj inMap outMap W e s hs E hE e₀ ℓ hℓ ha har r hr
    (fun j => V.obj (x (levelIndex g j))) b bStd hb T₀ bL hbL
    (fun j => i₀.inv ≫ V.map (a 0 (levelIndex g j) (Fin.zero_le _)))
    (fun j => V.map (a _ _ (levelIndex_mono g j.le_succ)))
    (Handles.exists_eq_smul_of_iso hend iS hne _)
    (fun j _ => by rw [Category.assoc, ← V.map_comp, hcomp]) hustep hin
    (fun j => (κ j).inv ≫ V.map (a' _ _ (Fin.le_last (levelIndex g j).rev)) ≫ i₁.hom)
    (fun j => (κ (j + 1)).inv ≫ V.map (a' _ _ (rev_levelIndex_le g j.le_succ)) ≫ (κ j).hom)
    (hend _)
    (fun j _ => by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [← V.map_comp_assoc, hcomp'])
    hwstep hout hzero hT

end FusionFieldTheory
