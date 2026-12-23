/-
The clause of the handlebodies from the towers of the standard one.
-/
import Canon.Bordism.ThreeDimExtendedTQFT
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.StandardRegion
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.Classes
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.LevelColours
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Values

/-!
# The clause of the handlebodies

Let a bordism be realised by the standard handlebody, carried with its end to the standard
surface, and let the vectors of the classes of bundles on the end come from vectors of the
classes on the standard surface.  If the vector of the bordism is that of a tower of handles on
which the vectors of the tuples add up, and the covector of the reversed bordism is that of a
reversed tower on which they restrict and takes to zero the colours with a meridian that is not
contracted, then the bordism is the weighted sum of the vectors of the classes that extend and
its reverse reads these classes: the clause of the handlebodies in
`FusionFieldTheory.value_eq_partitionFunction_of_surfaceVectors`.

## Main results

* `FusionFieldTheory.exists_handleVectors`: **the clause of the handlebodies.**
* `FusionFieldTheory.exists_handleVectors_zero`: **the clause at genus zero**, where the value of
  the sphere is the unit and there is one class.
-/

open scoped Manifold ContDiff
open CategoryTheory BordismB FiniteGauge FiniteGauge.PrincipalBundleB Manifold3 Topology
open Surface.StandardModel (carrier radius)

noncomputable section

namespace FusionFieldTheory

variable {G : Type} [Group G] {B : Type} [TopologicalSpace B] {g : ℕ}

/-- Pulling back along the symmetric map after a homeomorphism gives the class back. -/
theorem classPullback_classPullback_symm {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (s : X ≃ₜ Y) (P : BundleClass G X) :
    classPullback (s : C(X, Y)) (classPullback (s.symm : C(Y, X)) P) = P := by
  rw [classPullback_comp]
  conv_rhs => rw [← classPullback_id P]
  exact congrArg (classPullback · P) (ContinuousMap.ext s.symm_apply_apply)

/-- A colour of every class on a closed surface. -/
theorem exists_colour_classPullback_eq {L : ClosedOrientedManifold 2} (E : PrincipalBundleB G B)
    [Nonempty E.TotalSpace]
    (hE : ∀ (m : ℕ) (w : E.TotalSpace), Subsingleton (HomotopyGroup.Pi m E.TotalSpace w))
    (s : carrier g ≃ₜ L.carrier) (P : BundleClass G L.carrier) :
    ∃ f : C(carrier g, B), classPullback f ⟦E⟧ = classPullback (s : C(carrier g, L.carrier)) P := by
  obtain ⟨c, hc⟩ := exists_classPullback_eq (S := L.carrier) (d := 2)
    (fun x => ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x).transHomeomorph
      (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph, mem_chart_source _ x⟩) E hE P
  exact ⟨c.comp (s : C(carrier g, L.carrier)), by rw [← hc, classPullback_comp]⟩

/-- **The clause of the handlebodies** of
`FusionFieldTheory.value_eq_partitionFunction_of_surfaceVectors`. See the module's doc. -/
theorem exists_handleVectors [Fintype G] {k : Type} [Field k] [CharZero k] {C : Type*} [Category C]
    [Preadditive C] [Linear k C] {one : C} (obj : ClosedOrientedManifold 2 → C)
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
    {a : ℝ} (ha : 0 < a) (har : a < radius g) (r : Fin g → ℝ) (hr : ∀ i, |r i| ≤ radius g)
    (S : ℕ → C) (b : ∀ j, (Fin j → G) → (one ⟶ S j))
    (bStd : BundleClass G (carrier g) → (one ⟶ S g))
    (hb : ∀ x : Fin g → G, b g x =
      bStd (classPullback ((Handles.handleColour ha har (ℓ ∘ x)).comp
        (Handles.carrierIncl g)) ⟦E⟧))
    (T₀ : S g ≅ obj L) (bL : BundleClass G L.carrier → (one ⟶ obj L))
    (hbL : ∀ P, bStd P ≫ T₀.hom = bL (classPullback (s.symm : C(L.carrier, carrier g)) P))
    (h : ∀ j, one ⟶ S j) (u : ∀ j, S j ⟶ S (j + 1)) (hh₀ : ∃ c : k, h 0 = c • b 0 Fin.elim0)
    (hu : ∀ j < g, h (j + 1) = h j ≫ u j)
    (hustep : ∀ j < g, ∃ c : k, ∀ x, b j x ≫ u j = c • ∑ y, b (j + 1) (Fin.snoc x y))
    (hin : ∃ c : k, inMap L (Hom.mk W) = c • (h g ≫ T₀.hom))
    (p : ∀ j, S j ⟶ one) (w : ∀ j, S (j + 1) ⟶ S j)
    (hp₀ : ∃ d : k, b 0 Fin.elim0 ≫ p 0 = d • 𝟙 one) (hp : ∀ j < g, p (j + 1) = w j ≫ p j)
    (hwstep : ∀ j < g, ∃ c : k, ∀ x, b (j + 1) x ≫ w j = c • b j (Fin.init x))
    (hout : ∃ c : k, T₀.hom ≫ outMap L (Hom.mk (BordismB.reverse W)) = c • p g)
    (hzero : ∀ (f : C(carrier g, B)) (i : Fin g),
      ¬((Handles.meridian i (hr i)).map f.continuous).Homotopic (Path.refl _) →
      ∃ (c : k) (X : C) (w' : S g ⟶ X) (p' : X ⟶ one),
        T₀.hom ≫ outMap L (Hom.mk (BordismB.reverse W)) = c • (w' ≫ p') ∧
          bStd (classPullback f ⟦E⟧) ≫ w' = 0)
    (hT : ∀ (φ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier) (hφ : L.orientation.Preserves L.orientation φ),
      ∃ T : obj L ⟶ obj L,
        (∀ P, bL P ≫ T = bL (classPullback (ContinuousMap.mk φ.symm φ.symm.continuous) P)) ∧
        inMap L ((Hom.mk W : ClosedOrientedManifold.empty 2 ⟶ L) ≫
          (ClosedOrientedManifold.isoOfDiffeo φ hφ).hom) = inMap L (Hom.mk W) ≫ T) :
    ∃ (b : BundleClass G L.carrier → (one ⟶ obj L)) (c d : k),
      inMap L (Hom.mk W) = c • ∑ᶠ P ∈ extendingClasses W, (classMass P : k) • b P ∧
      (∀ P, b P ≫ outMap L (Hom.mk (BordismB.reverse W)) =
        Set.indicator (extendingClasses W) (fun _ => d) P • 𝟙 one) ∧
      ∀ (φ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier) (hφ : L.orientation.Preserves L.orientation φ),
        ∃ T : obj L ⟶ obj L,
          (∀ P, b P ≫ T = b (classPullback (ContinuousMap.mk φ.symm φ.symm.continuous) P)) ∧
          inMap L ((Hom.mk W : ClosedOrientedManifold.empty 2 ⟶ L) ≫
            (ClosedOrientedManifold.isoOfDiffeo φ hφ).hom) = inMap L (Hom.mk W) ≫ T := by
  obtain ⟨hrange, hcard⟩ := Handles.range_carrierColour_and_card k E e₀ ℓ hℓ ha har
  obtain ⟨hrange', hcard'⟩ := range_and_card_of_homeomorph e s hs k _ hrange hcard
  let si : C(L.carrier, carrier g) := s.symm
  let σ : (Fin g → G) → BundleClass G L.carrier := fun x => classPullback si (classPullback
    ((Handles.handleColour ha har (ℓ ∘ x)).comp (Handles.carrierIncl g)) ⟦E⟧)
  let β : BundleClass G L.carrier → (one ⟶ S g) := fun P =>
    bStd (classPullback (s : C(carrier g, L.carrier)) P)
  have hβ : ∀ x, b g x = β (σ x) := fun x => (hb x).trans
    (congrArg bStd (classPullback_classPullback_symm s _).symm)
  have hβL : ∀ P, β P ≫ T₀.hom = bL P := fun P =>
    (hbL _).trans (congrArg bL (classPullback_classPullback_symm s.symm P))
  obtain ⟨c, hc⟩ := Handles.Tower.exists_eq_smul_finsum_classMass g S h u b β σ hh₀ hu
    hustep hβ hcard'
  obtain ⟨c₀, hc₀⟩ := hin
  obtain ⟨d₀, hd₀⟩ := hout
  obtain ⟨d₁, hd₁⟩ := hp₀
  obtain ⟨d, hd⟩ := Handles.Tower.exists_comp_eq_indicator g S (fun j => d₀ • p j) w b β σ
    ⟨d₀ * d₁, by rw [Linear.comp_smul, hd₁, smul_smul]⟩
    (fun j hj => by rw [hp j hj, Linear.comp_smul]) hwstep hβ fun P hP => by
      rw [hrange'] at hP
      obtain ⟨f, hf⟩ := exists_colour_classPullback_eq E hE s P
      obtain ⟨i, hi⟩ := Handles.exists_not_homotopic_map_meridian E f r hr fun hmem => hP
        ((mem_extendingClasses_iff_of_homeomorph e s hs P).2 (hf ▸ hmem))
      obtain ⟨c', X, w', p', hout', hw'⟩ := hzero f i hi
      change bStd (classPullback (s : C(carrier g, L.carrier)) P) ≫ (d₀ • p g) = 0
      rw [← hd₀, ← hf, hout', Linear.comp_smul, ← Category.assoc, hw', Limits.zero_comp,
        smul_zero]
  refine ⟨bL, c₀ * c, d, ?_, fun P => ?_, hT⟩
  · rw [hc₀, hc, Linear.smul_comp, smul_smul]
    refine congrArg ((c₀ * c) • ·) ?_
    refine Eq.trans (((Linear.rightComp k one T₀.hom).toAddMonoidHom.map_finsum_mem _
      (Set.finite_range σ))) ?_
    change (∑ᶠ P ∈ Set.range σ, (((classMass P : k) • β P) ≫ T₀.hom)) = _
    simp only [Linear.smul_comp, hβL]
    exact congrArg (fun A => ∑ᶠ P ∈ A, (classMass P : k) • bL P) hrange'
  · refine Eq.trans ?_ ((hd P).trans (congrArg
      (fun A : Set (BundleClass G L.carrier) => A.indicator (fun _ => d) P • 𝟙 one) hrange'))
    rw [← hβL P, Category.assoc, hd₀]

/-- Every class on the sphere extends over the ball and there is one. -/
theorem subsingleton_bundleClass_carrier_zero [Finite G] :
    (∀ c : BundleClass G (carrier 0), c ∈ Set.range (classPullback (Handles.carrierIncl 0))) ∧
      Subsingleton (BundleClass G (carrier 0)) := by
  have h : ∀ c : BundleClass G (carrier 0),
      c ∈ Set.range (classPullback (Handles.carrierIncl 0)) := fun c => by
    induction c using Quotient.inductionOn with
    | _ P =>
      obtain ⟨S⟩ := P.nonempty_points
      exact (Handles.mem_range_classPullback_carrierIncl_iff (fun i => i.elim0) (fun i => i.elim0)
        P S).2 fun i => i.elim0
  refine ⟨h, ⟨fun c c' => ?_⟩⟩
  have hd := h c
  have hd' := h c'
  rw [← Handles.range_classPullback_carrierShadow] at hd hd'
  obtain ⟨d, rfl⟩ := hd
  obtain ⟨d', rfl⟩ := hd'
  refine congrArg _ ?_
  induction d using Quotient.inductionOn with
  | _ Q =>
  induction d' using Quotient.inductionOn with
  | _ Q' =>
  have := Handles.pathConnectedSpace_planarDomain 0
  have := Handles.locallyPathConnectedSpace_planarDomain 0
  let x : Handles.planarDomain 0 := Handles.lowPoint 0
  obtain ⟨e⟩ := Q.nonempty_fiber x
  obtain ⟨e'⟩ := Q'.nonempty_fiber x
  have hx := (Handles.bijective_loopValues x (fun i => i.elim0)
    fun v => ⟨(1 : FundamentalGroup (Handles.planarDomain 0) x →* G), funext fun i => i.elim0⟩).1
  refine Quotient.sound ((isIsomorphic_iff_conj Q Q' e e').2 ⟨1, fun γ => ?_⟩)
  rw [hx (a₁ := Q'.holonomy e') (a₂ := Q.holonomy e) (funext fun i => i.elim0), one_mul, inv_one,
    mul_one]

/-- **The clause of the handlebodies at genus zero.** If the value of the sphere is isomorphic to
the unit, whose endomorphisms are scalars, and a natural family of vectors does not vanish, the
ball is a multiple of the vector of the one class and its reverse reads it. -/
theorem exists_handleVectors_zero [Finite G] {k : Type} [Field k] [CharZero k] {C : Type*}
    [Category C] [Preadditive C] [Linear k C] {one : C} (obj : ClosedOrientedManifold 2 → C)
    (inMap : ∀ L, (ClosedOrientedManifold.empty 2 ⟶ L) → (one ⟶ obj L))
    (outMap : ∀ L, (L ⟶ ClosedOrientedManifold.empty 2) → (obj L ⟶ one))
    {L : ClosedOrientedManifold 2} (W : BordismB (ClosedOrientedManifold.empty 2) L)
    (e : smoothHandlebody 0 ≃ₜ W.carrier) (s : carrier 0 ≃ₜ L.carrier)
    (hs : ∀ q, W.outEnd (s q) = e (Handles.carrierIncl 0 q))
    (hend : ∀ f : one ⟶ one, ∃ c : k, f = c • 𝟙 one) (i : obj L ≅ one)
    (bL : BundleClass G L.carrier → (one ⟶ obj L)) (hne : ∃ P, bL P ≠ 0)
    (hT : ∀ (φ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier) (hφ : L.orientation.Preserves L.orientation φ),
      ∃ T : obj L ⟶ obj L,
        (∀ P, bL P ≫ T = bL (classPullback (ContinuousMap.mk φ.symm φ.symm.continuous) P)) ∧
        inMap L ((Hom.mk W : ClosedOrientedManifold.empty 2 ⟶ L) ≫
          (ClosedOrientedManifold.isoOfDiffeo φ hφ).hom) = inMap L (Hom.mk W) ≫ T) :
    ∃ (b : BundleClass G L.carrier → (one ⟶ obj L)) (c d : k),
      inMap L (Hom.mk W) = c • ∑ᶠ P ∈ extendingClasses W, (classMass P : k) • b P ∧
      (∀ P, b P ≫ outMap L (Hom.mk (BordismB.reverse W)) =
        Set.indicator (extendingClasses W) (fun _ => d) P • 𝟙 one) ∧
      ∀ (φ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier) (hφ : L.orientation.Preserves L.orientation φ),
        ∃ T : obj L ⟶ obj L,
          (∀ P, b P ≫ T = b (classPullback (ContinuousMap.mk φ.symm φ.symm.continuous) P)) ∧
          inMap L ((Hom.mk W : ClosedOrientedManifold.empty 2 ⟶ L) ≫
            (ClosedOrientedManifold.isoOfDiffeo φ hφ).hom) = inMap L (Hom.mk W) ≫ T := by
  obtain ⟨P, hP⟩ := hne
  obtain ⟨hext, hsub⟩ := subsingleton_bundleClass_carrier_zero (G := G)
  have hone : extendingClasses W = {P} := Set.eq_singleton_iff_unique_mem.2
    ⟨(mem_extendingClasses_iff_of_homeomorph e s hs P).2 (hext _), fun P' _ => by
      rw [← classPullback_classPullback_symm s.symm P', ← classPullback_classPullback_symm s.symm P]
      exact congrArg _ (Subsingleton.elim _ _)⟩
  have : PathConnectedSpace (carrier 0) :=
    isPathConnected_iff_pathConnectedSpace.1 (Surface.StandardModel.isPathConnected_carrier 0)
  have : PathConnectedSpace L.carrier := s.surjective.pathConnectedSpace s.continuous
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 2) L.carrier
  have hm : (classMass P : k) ≠ 0 := by
    induction P using Quotient.inductionOn with
    | _ Q =>
      obtain ⟨x⟩ := (inferInstance : PathConnectedSpace L.carrier).nonempty
      obtain ⟨q⟩ := Q.nonempty_fiber x
      change ((1 / (Nat.card (Aut Q) : ℚ) : ℚ) : k) ≠ 0
      rw [Q.card_aut q]
      exact Rat.cast_ne_zero.2 (one_div_ne_zero (Nat.cast_ne_zero.2 Nat.card_pos.ne'))
  obtain ⟨c, hc⟩ : ∃ c : k, inMap L (Hom.mk W) = c • bL P := by
    obtain ⟨a, ha⟩ := hend (bL P ≫ i.hom)
    obtain ⟨a', ha'⟩ := hend (inMap L (Hom.mk W) ≫ i.hom)
    have ha₀ : a ≠ 0 := by
      rintro rfl
      rw [zero_smul] at ha
      exact hP ((cancel_mono i.hom).1 (ha.trans Limits.zero_comp.symm))
    refine ⟨a' / a, (cancel_mono i.hom).1 ?_⟩
    rw [ha', Linear.smul_comp, ha, smul_smul, div_mul_cancel₀ _ ha₀]
  obtain ⟨d, hd⟩ := hend (bL P ≫ outMap L (Hom.mk (BordismB.reverse W)))
  refine ⟨bL, c / (classMass P : k), d, ?_, fun P' => ?_, hT⟩
  · rw [hone, finsum_mem_singleton, smul_smul, div_mul_cancel₀ _ hm, hc]
  · rw [hone]
    obtain rfl : P' = P := by
      rw [← classPullback_classPullback_symm s.symm P', ← classPullback_classPullback_symm s.symm P]
      exact congrArg _ (hsub.elim _ _)
    rw [Set.indicator_of_mem (Set.mem_singleton _), hd]

end FusionFieldTheory
