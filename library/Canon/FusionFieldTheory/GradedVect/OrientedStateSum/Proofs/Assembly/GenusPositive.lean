/-
The clause of the handlebodies from the surfaces of the levels of the tower.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.StandardTower
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.SurfaceWiring

/-!
# The handlebodies of positive genus

Let a surface be given at each level of the two chains of a tower, lying in the standard
handlebody, the last being the standard surface, with a vector for each of its classes of
bundles at the object of the first chain and the comparison of the objects of the two chains.
The colours of the tuples, restricted to the levels, give the vectors of the tuples.  If the last
level goes to the end of the bordism by a morphism that carries the vectors along, and with it
the long sides of the chains are, up to isomorphisms at the empty ends, the cells of the bordism
and of its reverse, then only the equations of the steps at these vectors, where the vectors of a
whole level may also vanish as the equation of a 2-handle allows, and the clause of the zeros
are left for the clause of the handlebodies; the latter comes from a tower in which the
meridian is cut by the first step.

## Main definitions and results

* `FusionFieldTheory.Handles.Tower.levelPlace`, `FusionFieldTheory.Handles.Tower.levelTuple`,
  `FusionFieldTheory.Handles.Tower.levelVector`: the vectors of the tuples at the levels.
* `FusionFieldTheory.exists_killingFactor`: a meridian cut by another tower.
* `FusionFieldTheory.exists_handleVectors_of_levels`: **the clause from the levels.**
-/

open scoped Manifold ContDiff
open CategoryTheory BordismB FiniteGauge FiniteGauge.PrincipalBundleB Manifold3 Topology
open Surface.StandardModel (carrier radius)

noncomputable section

namespace FusionFieldTheory

variable {G : Type} [Group G] {B : Type} [TopologicalSpace B] {g : ℕ}

namespace Handles.Tower

/-- The level `j` of the tower of genus `g`; the levels beyond the last are the last. -/
def levelPlace (g j : ℕ) : Fin (g + 1) :=
  ⟨min j g, Nat.lt_succ_of_le (min_le_right j g)⟩

/-- The tuple of `g` elements of a tuple of `j`: the holes beyond have the element one. -/
def levelTuple (g : ℕ) {j : ℕ} (z : Fin j → G) (i : Fin g) : G :=
  if h : (i : ℕ) < j then z ⟨i, h⟩ else 1

/-- A tuple of `g` elements is its own tuple. -/
theorem levelTuple_self (z : Fin g → G) : levelTuple g z = z :=
  funext fun i => dif_pos i.2

variable {C : Type*} [Category C] {one : C} {O : Fin (g + 1) → C}
  {S : Fin (g + 1) → Type} [∀ l, TopologicalSpace (S l)] (Ψ : ∀ l, C(S l, smoothHandlebody g))
  (vec : ∀ l, BundleClass G (S l) → (one ⟶ O l)) (E : PrincipalBundleB G B) {b₀ : B}
  (ℓ : G → Path b₀ b₀) {a₀ : ℝ} (ha : 0 < a₀) (har : a₀ < radius g)

/-- **The vector of a tuple at a level.** It is that of the colour of the tuple on the surface of
the level. -/
def levelVector (j : ℕ) (z : Fin j → G) : one ⟶ O (levelPlace g j) :=
  vec _ (classPullback ((handleColour ha har (ℓ ∘ levelTuple g z)).comp (Ψ _)) ⟦E⟧)

/-- At the last level the vectors of the tuples are those of their colours of the standard
surface. -/
theorem levelVector_self (σ : S (levelPlace g g) ≃ₜ carrier g)
    (hσ : ∀ q, Ψ _ q = carrierIncl g (σ q)) (z : Fin g → G) :
    levelVector Ψ vec E ℓ ha har g z = vec _ (classPullback
      (σ : C(S (levelPlace g g), carrier g))
      (classPullback ((handleColour ha har (ℓ ∘ z)).comp (carrierIncl g)) ⟦E⟧)) := by
  rw [levelVector, levelTuple_self, classPullback_comp]
  exact congrArg (fun F => vec _ (classPullback F ⟦E⟧))
    (ContinuousMap.ext fun q => congrArg (handleColour ha har (ℓ ∘ z)) (hσ q))

end Handles.Tower

open Handles.Tower (levelIndex levelIndex_mono rev_levelIndex_le levelPlace levelVector)

/-- **A meridian cut by another tower.** If a second tower reaches the object of the surface with
the same vectors and its covector factors through a step that kills a vector, then so does the
covector of the first, at the vector of the same class. -/
theorem exists_killingFactor {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {one O S S' X : C} {out : O ⟶ one} (T : S ≅ O) (T' : S' ≅ O) {w : S' ⟶ X}
    {p : X ⟶ one} (hout : ∃ c : k, T'.hom ≫ out = c • (w ≫ p)) {v : one ⟶ S} {v' : one ⟶ S'}
    (hv : v ≫ T.hom = v' ≫ T'.hom) (hkill : v' ≫ w = 0) :
    ∃ (c : k) (Y : C) (w₁ : S ⟶ Y) (p₁ : Y ⟶ one),
      T.hom ≫ out = c • (w₁ ≫ p₁) ∧ v ≫ w₁ = 0 := by
  obtain ⟨c, hc⟩ := hout
  refine ⟨c, X, T.hom ≫ T'.inv ≫ w, p, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, ← Linear.comp_smul, ← Linear.comp_smul, ← hc,
      Iso.inv_hom_id_assoc]
  · rw [← Category.assoc, hv, Category.assoc, Iso.hom_inv_id_assoc, hkill]

omit [Group G] in
/-- If the vectors of all the tuples at some level vanish, so does the long side of a chain. -/
theorem comp_map_eq_zero_of_level [Fintype G] {k : Type} [Field k] {C : Type*} [Category C]
    [Preadditive C] [Linear k C] {one : C} {D : Type*} [Category D] (V : D ⥤ C)
    (hend : ∀ f : one ⟶ one, ∃ c : k, f = c • 𝟙 one) (x : Fin (g + 2) → D)
    (a : ∀ i j, i ≤ j → (x i ⟶ x j))
    (hcomp : ∀ i j l (hij : i ≤ j) (hjl : j ≤ l), a i j hij ≫ a j l hjl = a i l (hij.trans hjl))
    (i₀ : V.obj (x 0) ≅ one) (iS : V.obj (x (levelIndex g 0)) ≅ one)
    (b : ∀ j, (Fin j → G) → (one ⟶ V.obj (x (levelIndex g j)))) (hne : b 0 Fin.elim0 ≠ 0)
    (hustep : ∀ j < g, ∃ c : k, ∀ z,
      b j z ≫ V.map (a _ _ (levelIndex_mono g j.le_succ)) = c • ∑ u, b (j + 1) (Fin.snoc z u))
    {n : ℕ} (hn : n ≤ g) (hz : ∀ z, b n z = 0) :
    i₀.inv ≫ V.map (a 0 (levelIndex g g) (Fin.zero_le _)) = 0 := by
  obtain ⟨c, hc⟩ := Handles.exists_eq_smul_sum_tuples
    (V := fun j => one ⟶ V.obj (x (levelIndex g j))) n
    (fun j => i₀.inv ≫ V.map (a 0 (levelIndex g j) (Fin.zero_le _)))
    (fun j => Linear.rightComp k one (V.map (a _ _ (levelIndex_mono g j.le_succ)))) b
    (Handles.exists_eq_smul_of_iso hend iS hne _)
    (fun j _ => by rw [Linear.rightComp_apply, Category.assoc, ← V.map_comp, hcomp])
    (fun j hj => hustep j (hj.trans_le hn))
  simp only [hz, Finset.sum_const_zero, smul_zero] at hc
  rw [← hcomp 0 (levelIndex g n) (levelIndex g g) (Fin.zero_le _) (levelIndex_mono g hn),
    V.map_comp, ← Category.assoc, hc, Limits.zero_comp]

/-- **The clause of the handlebodies from the levels.** See the module's doc. -/
theorem exists_handleVectors_of_levels [Fintype G] {k : Type} [Field k] [CharZero k]
    {C : Type*} [Category C] [Preadditive C] [Linear k C] {one : C}
    (hend : ∀ f : one ⟶ one, ∃ c : k, f = c • 𝟙 one) {D : Type*} [Category D] (V : D ⥤ C)
    {zObj : ClosedOrientedManifold 2 → D} {u u' : D} (i : V.obj u ≅ one) (i' : V.obj u' ≅ one)
    (lower : ∀ L, (ClosedOrientedManifold.empty 2 ⟶ L) → (u ⟶ zObj L))
    (upper : ∀ L, (L ⟶ ClosedOrientedManifold.empty 2) → (zObj L ⟶ u'))
    {L : ClosedOrientedManifold 2} (W : BordismB (ClosedOrientedManifold.empty 2) L)
    (e : smoothHandlebody g ≃ₜ W.carrier) (s : carrier g ≃ₜ L.carrier)
    (hs : ∀ q, W.outEnd (s q) = e (Handles.carrierIncl g q))
    {b₀ : B} (E : PrincipalBundleB G B) [Nonempty E.TotalSpace]
    (hE : ∀ (m : ℕ) (w : E.TotalSpace), Subsingleton (HomotopyGroup.Pi m E.TotalSpace w))
    (e₀ : E.proj ⁻¹' {b₀}) (ℓ : G → Path b₀ b₀)
    (hℓ : ∀ u, E.holonomy e₀
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (ℓ u))) = u)
    {a₀ : ℝ} (ha : 0 < a₀) (har : a₀ < radius g) (r : Fin g → ℝ) (hr : ∀ i, |r i| ≤ radius g)
    (x : Fin (g + 2) → D) (a : ∀ i j, i ≤ j → (x i ⟶ x j))
    (hcomp : ∀ i j l (hij : i ≤ j) (hjl : j ≤ l), a i j hij ≫ a j l hjl = a i l (hij.trans hjl))
    (y : Fin (g + 2) → D) (a' : ∀ i j, i ≤ j → (y i ⟶ y j))
    (hcomp' : ∀ i j l (hij : i ≤ j) (hjl : j ≤ l),
      a' i j hij ≫ a' j l hjl = a' i l (hij.trans hjl))
    (i₀ : V.obj (x 0) ≅ one) (i₁ : V.obj (y (Fin.last (g + 1))) ≅ one)
    {S : Fin (g + 1) → Type} [∀ l, TopologicalSpace (S l)]
    (Ψ : ∀ l, C(S l, smoothHandlebody g)) (σ : S (levelPlace g g) ≃ₜ carrier g)
    (hσ : ∀ q, Ψ _ q = Handles.carrierIncl g (σ q))
    (vec : ∀ l : Fin (g + 1), BundleClass G (S l) → (one ⟶ V.obj (x l.succ)))
    (m : ∀ l : Fin (g + 1), y l.succ.rev ≅ x l.succ)
    (iS : V.obj (x (levelIndex g 0)) ≅ one)
    (hne : levelVector Ψ vec E ℓ ha har 0 Fin.elim0 ≠ 0)
    (hustep : ∀ j < g, ∃ c : k, ∀ z,
      levelVector Ψ vec E ℓ ha har j z ≫ V.map (a _ _ (levelIndex_mono g j.le_succ)) =
        c • ∑ t, levelVector Ψ vec E ℓ ha har (j + 1) (Fin.snoc z t))
    (hwstep : ∀ j < g, (∀ z, levelVector Ψ vec E ℓ ha har j z = 0) ∨ ∃ c : k, ∀ z,
      levelVector Ψ vec E ℓ ha har (j + 1) z ≫ V.map (m (levelPlace g (j + 1))).inv ≫
          V.map (a' _ _ (rev_levelIndex_le g j.le_succ)) ≫ V.map (m (levelPlace g j)).hom =
        c • levelVector Ψ vec E ℓ ha har j (Fin.init z))
    (P : x (levelIndex g g) ≅ zObj L)
    (bL : BundleClass G L.carrier → (one ⟶ V.obj (zObj L)))
    (γ : S (levelPlace g g) ≃ₜ L.carrier) (hγ : ∀ q, γ q = s (σ q))
    (hP : ∀ Q, vec _ Q ≫ V.map P.hom =
      bL (classPullback (γ.symm : C(L.carrier, S (levelPlace g g))) Q))
    (hlow : ∃ α : x 0 ⟶ u, IsIso α ∧
      a 0 (levelIndex g g) (Fin.zero_le _) ≫ P.hom = α ≫ lower L (Hom.mk W))
    (hup : ∃ α : y (Fin.last (g + 1)) ⟶ u', IsIso α ∧
      (m (levelPlace g g)).hom ≫ P.hom ≫ upper L (Hom.mk W.reverse) =
        a' _ _ (Fin.le_last (levelIndex g g).rev) ≫ α)
    (hzero : ∀ (f : C(carrier g, B)) (i₂ : Fin g),
      ¬((Handles.meridian i₂ (hr i₂)).map f.continuous).Homotopic (Path.refl _) →
      ∃ (c : k) (X : C) (w : V.obj (x (levelIndex g g)) ⟶ X) (p : X ⟶ one),
        V.map P.hom ≫ V.map (upper L (Hom.mk W.reverse)) ≫ i'.hom = c • (w ≫ p) ∧
          vec _ (classPullback (σ : C(S (levelPlace g g), carrier g))
            (classPullback f ⟦E⟧)) ≫ w = 0)
    (hT : ∀ (φ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier) (hφ : L.orientation.Preserves L.orientation φ),
      ∃ T : V.obj (zObj L) ⟶ V.obj (zObj L),
        (∀ Q, bL Q ≫ T = bL (classPullback (ContinuousMap.mk φ.symm φ.symm.continuous) Q)) ∧
        i.inv ≫ V.map (lower L ((Hom.mk W : ClosedOrientedManifold.empty 2 ⟶ L) ≫
          (ClosedOrientedManifold.isoOfDiffeo φ hφ).hom)) =
          (i.inv ≫ V.map (lower L (Hom.mk W))) ≫ T) :
    ∃ (b : BundleClass G L.carrier → (one ⟶ V.obj (zObj L))) (c d : k),
      i.inv ≫ V.map (lower L (Hom.mk W)) =
        c • ∑ᶠ Q ∈ extendingClasses W, (classMass Q : k) • b Q ∧
      (∀ Q, b Q ≫ V.map (upper L (Hom.mk W.reverse)) ≫ i'.hom =
        Set.indicator (extendingClasses W) (fun _ => d) Q • 𝟙 one) ∧
      ∀ (φ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier) (hφ : L.orientation.Preserves L.orientation φ),
        ∃ T : V.obj (zObj L) ⟶ V.obj (zObj L),
          (∀ Q, b Q ≫ T = b (classPullback (ContinuousMap.mk φ.symm φ.symm.continuous) Q)) ∧
          i.inv ≫ V.map (lower L ((Hom.mk W : ClosedOrientedManifold.empty 2 ⟶ L) ≫
            (ClosedOrientedManifold.isoOfDiffeo φ hφ).hom)) =
            (i.inv ≫ V.map (lower L (Hom.mk W))) ≫ T := by
  obtain ⟨α, hα, hlow⟩ := hlow
  obtain ⟨β, hβ, hup⟩ := hup
  by_cases hdeg : ∃ n < g, ∀ z, levelVector Ψ vec E ℓ ha har n z = 0
  · obtain ⟨n, hn, hz⟩ := hdeg
    have hzero' : i.inv ≫ V.map (lower L (Hom.mk W)) = 0 := by
      obtain ⟨c, hc⟩ := exists_eq_smul_of_lower hend V hlow i i₀
      rw [hc, comp_map_eq_zero_of_level V hend x a hcomp i₀ iS
        (levelVector Ψ vec E ℓ ha har) hne hustep hn.le hz, Limits.zero_comp, smul_zero]
    refine ⟨fun _ => 0, 0, 0, by simp [hzero'], fun Q => by simp, fun φ hφ => ?_⟩
    obtain ⟨T, -, hT⟩ := hT φ hφ
    exact ⟨T, fun _ => Limits.zero_comp, hT⟩
  replace hwstep := fun j hj => (hwstep j hj).resolve_left fun h => hdeg ⟨j, hj, h⟩
  refine exists_handleVectors_of_chains (fun L => V.obj (zObj L))
    (fun L f => i.inv ≫ V.map (lower L f)) (fun L f => V.map (upper L f) ≫ i'.hom) W e s hs E hE
    e₀ ℓ hℓ ha har r hr hend V x a hcomp y a' hcomp' i₀ i₁ (fun j => V.mapIso (m (levelPlace g j)))
    (levelVector Ψ vec E ℓ ha har)
    (fun Q => vec _ (classPullback (σ : C(S (levelPlace g g), carrier g)) Q))
    (Handles.Tower.levelVector_self Ψ vec E ℓ ha har σ hσ) iS hne hustep hwstep (V.mapIso P) bL
    (fun Q => (hP _).trans (congrArg bL ?_)) (exists_eq_smul_of_lower hend V hlow i i₀) ?_ hzero hT
  · rw [classPullback_comp]
    refine congrArg (classPullback · Q) (ContinuousMap.ext fun q => ?_)
    refine s.injective (Eq.trans ?_ (s.apply_symm_apply q).symm)
    exact (hγ _).symm.trans (γ.apply_symm_apply q)
  · obtain ⟨c, hc⟩ := exists_eq_smul_of_upper (P := (m (levelPlace g g)).hom ≫ P.hom) hend V
      ((Category.assoc _ _ _).trans hup) i' i₁
    have key : ∀ {p q r : D} (m : p ≅ q) (P : q ⟶ r) {X : C} (F : V.obj r ⟶ X),
        V.map P ≫ F = V.map m.inv ≫ V.map (m.hom ≫ P) ≫ F := by simp
    exact ⟨c, (key (m (levelPlace g g)) P.hom _).trans
      ((congrArg (V.map (m (levelPlace g g)).inv ≫ ·) hc).trans (Linear.comp_smul _ _ _ _ _ _))⟩

end FusionFieldTheory
