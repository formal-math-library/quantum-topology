/-
The orientation of a filling matched along the end.
-/
import Canon.Lemmas.CassonGordon.Model.EquivariantGluing
import Canon.Lemmas.CassonGordon.SliceBound.CoverFilling
import Canon.Lemmas.Duality.OrientationSign

/-!
# Fillings matched in orientation

Over a path-connected base every point of a covering is joined to a translate of any other, so
orientations of the cylinder over the covering kept by the group differ by one sign.  So a filling
or the same filling with the opposite orientation is matched in orientation with any free oriented
space which has an end over the covering, turned over.

## Main results

* `CassonGordon.exists_smul_joined`.
* `CassonGordon.CoverFilling.exists_matched`.
-/

open Set Function Topology AlgebraicTopology
open scoped Manifold

noncomputable section

namespace CassonGordon

variable {G E M : Type} [CommGroup G] [MulAction G E] [TopologicalSpace E] [TopologicalSpace M]

/-- **Transitivity on components.**  Over a path-connected base some translate of each point of a
quotient covering is joined to any other. -/
theorem exists_smul_joined [PathConnectedSpace M] {π : C(E, M)} (hπ : IsQuotientCoveringMap π G)
    (x y : E) : ∃ g : G, Joined (g • x) y := by
  have hcs := hπ.toContinuousConstSMul
  let w := PathConnectedSpace.somePath (π x) (π y)
  have h0 : (w : C(unitInterval, M)) 0 = π x := w.source
  let Γ := hπ.isCoveringMap.liftPath w x h0
  have h1 : π (Γ 1) = π y :=
    (congrFun (hπ.isCoveringMap.liftPath_lifts w x h0) 1).trans w.target
  obtain ⟨g, hg⟩ := hπ.apply_eq_iff_mem_orbit.1 h1.symm
  refine ⟨g, ?_⟩
  have hx : Joined x (Γ 1) := ⟨⟨Γ, hπ.isCoveringMap.liftPath_zero w x h0, rfl⟩⟩
  have h := hx.map (hcs.continuous_const_smul g)
  rwa [show g • Γ 1 = y from hg] at h

variable {Z N A : Type} [ChartedSpace (EuclideanSpace ℝ (Fin 3)) E] [TopologicalSpace Z]
  [MulAction G Z] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N] [MulAction G N]
  [TopologicalSpace A] [MulAction G A] [ContinuousConstSMul G A]

/-- **The matched filling.**  A filling, with its orientation or the opposite one, is matched with
the orientation of a space with an equivariant end over the same covering, turned over. -/
theorem CoverFilling.exists_matched [PathConnectedSpace M] [T2Space A] [T2Space Z] [Nonempty E]
    [ContinuousConstSMul G Z] {π : C(E, M)} (hπ : IsQuotientCoveringMap π G)
    (F : CoverFilling G E Z N) {OA : singularChain A 4 → A → Prop} (hOA : IsOrientation OA)
    (hgA : ∀ g : G, MapsOrientation ((Homeomorph.smul g : A ≃ₜ A) : C(A, A)) OA OA)
    {e : C(E × ℝ, A)} (he : IsOpenEmbedding e)
    (hes : ∀ (g : G) (l : E) (t : ℝ), e (g • l, t) = g • e (l, t)) :
    ∃ F' : CoverFilling G E Z N, F'.cylinder = F.cylinder ∧ F'.incl = F.incl ∧
      F'.endMap = F.endMap ∧ F'.singularNhd = F.singularNhd ∧
      MapsOrientation
        ⟨fun p => F'.cylinder (flipLine p),
          F'.isCylinderEnd.isOpenEmbedding.continuous.comp continuous_flipLine⟩
        (pullbackOrientation e OA) F'.orientation := by
  have hcs := hπ.toContinuousConstSMul
  have : T2Space (E × ℝ) := he.isEmbedding.t2Space
  let fl : (E × ℝ) ≃ₜ (E × ℝ) :=
    { toFun := flipLine
      invFun := flipLine
      left_inv := flipLine_flipLine
      right_inv := flipLine_flipLine
      continuous_toFun := continuous_flipLine
      continuous_invFun := continuous_flipLine }
  let b : C(E × ℝ, Z) := ⟨fun p => F.cylinder (flipLine p),
    F.isCylinderEnd.isOpenEmbedding.continuous.comp continuous_flipLine⟩
  have hb : IsOpenEmbedding b := F.isCylinderEnd.isOpenEmbedding.comp fl.isOpenEmbedding
  -- the translates
  have hact : ∀ g : G, IsOpenEmbedding fun p : E × ℝ => (g • p.1, p.2) := fun g =>
    ((Homeomorph.smul g).prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
  let act : G → C(E × ℝ, E × ℝ) := fun g => ⟨fun p => (g • p.1, p.2), (hact g).continuous⟩
  obtain ⟨l₀⟩ := (inferInstance : Nonempty E)
  obtain ⟨u, hu⟩ := exists_units_agree (n := 4) (by norm_num) hOA F.isOrientation (a := e) (b := b)
    he hb (isConnected_connectedComponent (x := (l₀, (0 : ℝ)))).isPreconnected fun p => by
      obtain ⟨g, hg⟩ := exists_smul_joined hπ p.1 l₀
      refine ⟨act g, ?_, ?_, ?_⟩
      · refine pathComponent_subset_component _ (Joined.symm ?_)
        exact ⟨hg.somePath.prod (Joined.somePath (PathConnectedSpace.joined p.2 0))⟩
      · exact mapsOrientation_pullbackOrientation_of_commute (hact g).injective (hact g).isOpenMap
          (gA := ((Homeomorph.smul g : A ≃ₜ A) : C(A, A))) (Homeomorph.smul g).injective
          (fun q => hes g q.1 q.2) (hgA g)
      · exact mapsOrientation_pullbackOrientation_of_commute (hact g).injective (hact g).isOpenMap
          (gA := ((Homeomorph.smul g : Z ≃ₜ Z) : C(Z, Z))) (Homeomorph.smul g).injective
          (fun q => F.cylinder_smul g q.1 (-q.2)) (F.mapsOrientation_smul g _ fun _ => rfl)
  exact ⟨{ F with
      orientation := signedOrientation u F.orientation
      isOrientation := F.isOrientation.signed (by norm_num) u
      mapsOrientation_smul := fun g f hf => (F.mapsOrientation_smul g f hf).signed u },
    rfl, rfl, rfl, rfl, hu⟩

end CassonGordon
