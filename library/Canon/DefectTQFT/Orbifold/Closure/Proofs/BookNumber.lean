/-
The number of the books of one closed manifold at an orbifold datum.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Family.States
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Closed
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.GraphMap
import Canon.Lemmas.DefectTQFT.Orbifold.EmptyTriangulation
import Canon.Lemmas.SkeinStructure.Interface.IsGraphInvariant
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookWindows.Closed
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.RelativeIndependence
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.WeightedOneFour
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.WeightedPillow
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.WeightedTurned
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.OwnerWeights

/-!
# The number of the books of a closed manifold

The system of tetrahedra of an open book of a closed connected manifold is glued and, timed, is
regular, so the invariant of its weighted dual graph times the weights of its vertices is a value
of the manifold.  All values of glued systems without free faces agree with that of one
triangulation.  So the surgery sums of the operators of the books of one manifold, times the
weights of their vertices, are one number.

## Main results

* `FurtherProofs.Orbifold.isCentreWeighting_map`, `FurtherProofs.Orbifold.systemFactor_map`:
  homeomorphisms keep weightings and the weights of the vertices.
* `FurtherProofs.Orbifold.exists_isGluedValue_book`: the value of a manifold that a book gives.
* `FurtherProofs.Orbifold.exists_bookNumber`: the number of the books of a manifold.
-/

open Set CategoryTheory MonoidalCategory TensorCat DGGPR RibbonGraphB
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookLayering bookFlips)
open ReshetikhinTuraev (Component IsGraphInvariant surgeryFactor)
open ReshetikhinTuraev.braidClosureValue (signature)
open FieldTheoryResults.Orbifold
open scoped Manifold ContDiff

universe v u w' v'

noncomputable section

namespace FurtherProofs.Orbifold

/-! ### Systems carried by a homeomorphism -/

section Map

variable {W : Type} [TopologicalSpace W] {B B' : Set W} {T : TetraSystem W B}

/-- A homeomorphism keeps the weights of points. -/
theorem pointWeight_map (e : W ≃ₜ W) (he : e '' B = B') (x : W) :
    pointWeight B' (e x) = pointWeight B x := by
  unfold pointWeight
  congr 1
  rw [← he, e.injective.mem_set_image]

/-- A homeomorphism keeps a weighting. -/
theorem isCentreWeighting_map {u : Fin T.card → Fin 4 → Fin 4 → ℕ} (h : IsCentreWeighting T u)
    (e : W ≃ₜ W) (he : e '' B = B') : IsCentreWeighting (T.map e he) u := by
  classical
  intro x hx
  obtain ⟨t, a, b, hab, rfl⟩ := (T.map e he).mem_edgeCentres.1 hx
  show centreShare (T.map e he) u (e (T.edgeCentre t a b)) = pointWeight B' (e (T.edgeCentre t a b))
  refine Eq.trans ?_ ((h _ (T.mem_edgeCentres.2 ⟨t, a, b, hab, rfl⟩)).trans
    (pointWeight_map e he _).symm)
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun c _ => ?_
  exact if_congr (and_congr_right fun _ => e.injective.eq_iff) rfl rfl

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {k : Type*} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- A homeomorphism keeps the weights of the vertices. -/
theorem systemFactor_map (e : W ≃ₜ W) (he : e '' B = B') :
    systemFactor D (T.map e he) = systemFactor D T := by
  classical
  have h : vertexPoints (T.map e he) = (vertexPoints T).image e := by
    ext x
    simp only [Finset.mem_image, mem_vertexPoints]
    constructor
    · rintro ⟨t, a, rfl⟩
      exact ⟨_, ⟨t, a, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, a, rfl⟩, rfl⟩
      exact ⟨t, a, rfl⟩
  rw [systemFactor, systemFactor, h, Finset.sum_image fun x _ y _ h => e.injective h]
  simp only [pointWeight_map e he]

end Map

/-! ### The number of the books -/

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {D : SpecialOrbifoldDatum k θ}
  {W : BordismB (BordismB.ClosedOrientedManifold.empty 2) (BordismB.ClosedOrientedManifold.empty 2)}

omit [IsAlgClosed k] in
/-- **A regular glued system without free faces has a value**: the invariant of its weighted dual
graph times the weights of its vertices. -/
theorem exists_isGluedValue_closed [ConnectedSpace W.carrier] (Z : RTTheory k θ r)
    {T : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)} (hreg : T.IsRegular)
    (hglue : T.IsGlued) (hfree : ∀ a, T.mate a ≠ none)
    {u : Fin T.card → Fin 4 → Fin 4 → ℕ} (hu : IsCentreWeighting T u)
    (T' : InManifold C W.orientation) (hT' : T'.figure = (datumData D T u).innerFigure) {z : k}
    (hz : IsGraphInvariant k θ r T' 0 z) :
    ∃ f : Z.obj DecoratedSurface.empty ⟶ Z.obj DecoratedSurface.empty,
      IsGluedValue (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty) (V := W)
        D Z 0 T f ∧
      Z.unit.hom ≫ f ≫ Z.unit.inv = (systemFactor D T * z) • 𝟙 (𝟙_ (ModuleCat.{v} k)) := by
  obtain ⟨hd, Γ, hΓ, hmap⟩ := hreg.isGraphMap_of_isEmpty (S := DecoratedSurface.empty)
    (S' := DecoratedSurface.empty) hfree Z.map (datumData D T u) 0
  have hbd : (𝓡∂ (2 + 1)).boundary W.carrier = ∅ := by
    rw [W.boundary_eq, eq_empty_of_isEmpty {p : _ | _}, image_empty, image_empty, union_empty]
  obtain ⟨T₀, hT₀, -, hval⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT
    (⟨W, Γ, 0⟩ : DecoratedCobordism DecoratedSurface.empty DecoratedSurface.empty)
    ‹ConnectedSpace W.carrier›
  obtain rfl : T₀ = T' := InManifold.ext_figure ((Eq.trans hT₀ hΓ).trans hT'.symm)
  refine ⟨systemFactor D T • Z.map ⟨W, Γ, 0⟩,
    ⟨hreg.isOriented hbd hfree, hglue, u, hu, ⟨fun a ha => absurd ha (hfree a), hd⟩,
      _, hmap, rfl⟩, ?_⟩
  rw [Linear.smul_comp, Linear.comp_smul, hval z hz, smul_smul]
  simp [ReshetikhinTuraev.anomalyFactor]

/-- **Glued systems without free faces have one value.** -/
theorem isGluedValue_closed_unique (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ)
    (Z : RTTheory k θ r) {T₁ T₂ : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)}
    (h₁ : ∀ a, T₁.mate a ≠ none) (h₂ : ∀ a, T₂.mate a ≠ none)
    {f₁ f₂ : Z.obj DecoratedSurface.empty ⟶ Z.obj DecoratedSurface.empty}
    (hf₁ : IsGluedValue (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty) (V := W)
      D Z 0 T₁ f₁)
    (hf₂ : IsGluedValue (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty) (V := W)
      D Z 0 T₂ f₂) : f₁ = f₂ := by
  classical
  let τ : OrderedTriangulation BordismB.ExtendedSurface.empty.surface :=
    EmptyModel.triangulation _
  let X : BordismB.ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.ExtendedSurface.empty :=
    ⟨W, 0⟩
  have hS : halfDualSurface D BordismB.ExtendedSurface.empty τ = DecoratedSurface.empty := by
    have h : (halfDualSurface D BordismB.ExtendedSurface.empty τ).marks = ∅ :=
      eq_empty_of_forall_notMem fun p _ =>
        isEmptyElim (α := BordismB.ExtendedSurface.empty.surface.carrier) p.pt
    simp only [halfDualSurface, DecoratedSurface.empty] at h ⊢
    congr
  obtain ⟨t, -⟩ := exists_bordismTriangulation W τ τ
  have hends : ∀ {T : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)},
      (∀ a, T.mate a ≠ none) →
      freeFaces T = endFaces X.toBordismB (reversedEnd τ) (reversedEnd τ) := fun {T} hT => by
    have h0 : ∀ s : (reversedEnd τ).toTriangulation.Simplex 2, False := fun s =>
      isEmptyElim (α := BordismB.ExtendedSurface.empty.surface.carrier)
        (s.toSingular (stdSimplex.vertex 0))
    have : IsEmpty ((reversedEnd τ).toTriangulation.Simplex 2) := ⟨h0⟩
    rw [endFaces, range_eq_empty, range_eq_empty, union_empty, freeFaces,
      eq_empty_of_forall_notMem (fun a (ha : T.mate a = none) => hT a ha) (s := {a | T.mate a =
        none}), image_empty]
  have key : ∀ (M : Set (MarkedPoint C BordismB.ExtendedSurface.empty.surface)) (hM : M.Finite)
      (hi : Set.InjOn MarkedPoint.pt M), M = ∅ →
      ∀ (h : (⟨BordismB.ExtendedSurface.empty, M, hM, hi⟩ : DecoratedSurface C) =
        DecoratedSurface.empty) {f : Z.obj DecoratedSurface.empty ⟶ Z.obj DecoratedSurface.empty}
      {T : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)},
      IsGluedValue (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty) (V := W)
        D Z 0 T f →
      IsGluedValue (S := ⟨BordismB.ExtendedSurface.empty, M, hM, hi⟩)
        (S' := ⟨BordismB.ExtendedSurface.empty, M, hM, hi⟩) (V := W) D Z 0 T
        (eqToHom (congrArg Z.obj h) ≫ f ≫ eqToHom (congrArg Z.obj h.symm)) := by
    intro M hM hi hM0 h f T hf
    subst hM0
    simpa [DecoratedSurface.empty] using! hf
  have mem : ∀ {T : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier)}
      (_ : ∀ a, T.mate a ≠ none) {f : Z.obj DecoratedSurface.empty ⟶ Z.obj DecoratedSurface.empty},
      IsGluedValue (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty) (V := W)
        D Z 0 T f →
      eqToHom (congrArg Z.obj hS) ≫ f ≫ eqToHom (congrArg Z.obj hS.symm) ∈
        stateSet D Z (S := halfDualSurface D _ τ) (S' := halfDualSurface D _ τ) X.toBordismB
          X.weight (reversed t.toTriangulation) (reversedSign t.sign) (fun _ _ => PUnit.unit) := by
    intro T hT f hf
    have h := key _ _ _ (eq_empty_of_forall_notMem fun p _ =>
      isEmptyElim (α := BordismB.ExtendedSurface.empty.surface.carrier) p.pt) hS hf
    exact mem_stateSet_reversed_of_glued (hθ := hθ) hr (isWeightFree hθ hr Z D)
      (hasWeightedPillow D hθ.1.2) (hasWeightedBall_zeroOne D hθ.1.2)
      (hasWeightedBall_oneFour D hθ.1.2) (hasWeightedBall_threeFour D hθ.1.2) X τ τ t
      h (hends hT)
  have := stateSet_subsingleton (isWeightFree hθ hr Z D) (mem h₁ hf₁) (mem h₂ hf₂)
  exact (cancel_mono _).1 ((cancel_epi _).1 this)

/-- **Every book of a closed manifold gives a value of the manifold**: the weights of the vertices
times the surgery sum of the operator of the book with the coupons of any weighting. -/
theorem exists_isGluedValue_book (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ)
    (Z : RTTheory k θ r) [Fintype (TensorCat.SimpleClass C)] [ConnectedSpace W.carrier]
    (hB : (𝓡∂ (2 + 1)).boundary W.carrier = ∅) {Y : Type v'} [TopologicalSpace Y] {y : Y}
    {G : Type w'} [Group G] {φ : FundamentalGroup.Concat Y y ≃* G} {g : C(W.carrier, Y)} {n : ℕ}
    {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}
    (P : Presentation φ w t d W.orientation g) :
    ∃ (Cs : Fin (bookLayering w).flips → Set (page n)) (h : ℕ → page n → ℝ)
      (hh : IsHeights (fun j => (bookLayering w).quad j '' innerSquare) Cs h),
      ∀ u, IsCentreWeighting (P.system hh hB) u →
        ∃ ec : Fin P.m ≃ Component w,
          (∀ i, (Braid.strandPerm w).SameCycle (P.base (ec.symm (Component.mk w i))) i) ∧
          ∃ (T : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier))
            (f : Z.obj DecoratedSurface.empty ⟶ Z.obj DecoratedSurface.empty),
            (∀ a, T.mate a ≠ none) ∧
            IsGluedValue (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty) (V := W)
              D Z 0 T f ∧
            Z.unit.hom ≫ f ≫ Z.unit.inv =
              (systemFactor D (P.system hh hB) * (surgeryFactor k θ r (signature w) P.m *
                ∑ col : Fin P.m → TensorCat.SimpleClass C,
                  (∏ j, ribbonScalarDim k θ (col j).out) *
                    endScalar k (ribbonTrace θ (bookOp θ D.T
                      (fun i => (col (ec.symm (Component.mk w i))).out)
                      (fun i => congrArg (fun a => (col (ec.symm a)).out)
                        (Component.mk_strandPerm w i))
                      fun j => datumCoupon D ((P.system hh hB).positive j) (u j))))) •
                𝟙 (𝟙_ (ModuleCat.{v} k)) := by
  obtain ⟨Str, δ, hS, hfig⟩ := exists_isGraphInvariant_constBook hθ hr P hB D.T
  obtain ⟨Cs, h, hh, e, τ, rad, hT, hrad⟩ := P.exists_timed hS
  refine ⟨Cs, h, hh, fun u hu => ?_⟩
  have he : e '' (𝓡∂ (2 + 1)).boundary W.carrier = (𝓡∂ (2 + 1)).boundary W.carrier := by
    rw [hB, image_empty]
  obtain ⟨T', ec, hT', hec, hz⟩ := hfig Cs h hh e he τ rad hT hrad
    fun j => datumCoupon D ((P.system hh hB).positive j) (u j)
  have hfree : ∀ a, ((P.system hh hB).map e he).mate a ≠ none := fun _ => Option.some_ne_none _
  obtain ⟨f, hf, hval⟩ := exists_isGluedValue_closed Z
    (P.isRegular_system_map (he := he) hB hS hh hT) ((P.isGlued_system hh hB).map e he) hfree
    (isCentreWeighting_map hu e he) T' hT' hz
  exact ⟨ec, hec, _, f, hfree, hf, systemFactor_map D e he ▸ hval⟩

/-- **The books of a closed manifold have one number**: the weights of the vertices times the
surgery sum of the operator of the book with the coupons of any weighting. -/
theorem exists_bookNumber (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ)
    (Z : RTTheory k θ r) [Fintype (TensorCat.SimpleClass C)]
    (W : BordismB (BordismB.ClosedOrientedManifold.empty 2)
      (BordismB.ClosedOrientedManifold.empty 2)) [ConnectedSpace W.carrier]
    (hB : (𝓡∂ (2 + 1)).boundary W.carrier = ∅) {Y : Type v'} [TopologicalSpace Y] {y : Y}
    {G : Type w'} [Group G] (φ : FundamentalGroup.Concat Y y ≃* G) (g : C(W.carrier, Y)) :
    ∃ c : k, ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (t : Fin n → G) (d : Component w → G)
      (P : Presentation φ w t d W.orientation g),
      ∃ (Cs : Fin (bookLayering w).flips → Set (page n)) (h : ℕ → page n → ℝ)
        (hh : IsHeights (fun j => (bookLayering w).quad j '' innerSquare) Cs h),
      ∀ u, IsCentreWeighting (P.system hh hB) u →
        ∃ ec : Fin P.m ≃ Component w,
          (∀ i, (Braid.strandPerm w).SameCycle (P.base (ec.symm (Component.mk w i))) i) ∧
          systemFactor D (P.system hh hB) * (surgeryFactor k θ r (signature w) P.m *
            ∑ col : Fin P.m → TensorCat.SimpleClass C, (∏ j, ribbonScalarDim k θ (col j).out) *
              endScalar k (ribbonTrace θ (bookOp θ D.T
                (fun i => (col (ec.symm (Component.mk w i))).out)
                (fun i => congrArg (fun a => (col (ec.symm a)).out) (Component.mk_strandPerm w i))
                fun j => datumCoupon D ((P.system hh hB).positive j) (u j)))) = c := by
  classical
  let IsValue := fun f : Z.obj DecoratedSurface.empty ⟶ Z.obj DecoratedSurface.empty =>
    ∃ T : TetraSystem W.carrier ((𝓡∂ (2 + 1)).boundary W.carrier), (∀ a, T.mate a ≠ none) ∧
      IsGluedValue (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty) (V := W)
        D Z 0 T f
  refine ⟨if h : ∃ f, IsValue f then (Z.unit.hom ≫ h.choose ≫ Z.unit.inv).hom (1 : k) else 0,
    fun n w t d P => ?_⟩
  obtain ⟨Cs, h, hh, hbook⟩ := exists_isGluedValue_book (D := D) hθ hr Z hB P
  refine ⟨Cs, h, hh, fun u hu => ?_⟩
  obtain ⟨ec, hec, T, f, hfree, hf, hval⟩ := hbook u hu
  refine ⟨ec, hec, ?_⟩
  have hex : ∃ f, IsValue f := ⟨f, T, hfree, hf⟩
  obtain ⟨T₀, hfree₀, hf₀⟩ := hex.choose_spec
  rw [dif_pos hex, isGluedValue_closed_unique hθ hr Z hfree₀ hfree hf₀ hf, hval]
  simp

end FurtherProofs.Orbifold

end
