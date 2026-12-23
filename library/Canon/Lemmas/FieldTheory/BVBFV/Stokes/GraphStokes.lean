/-
Integration by parts for the integrand of a graph against a weight.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationStokes
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.Differential

/-!
# Stokes' theorem for the integrand of a graph away from the faces

Against a weight that vanishes near equal bulk points and near the boundary, the product of the
differential of the weight with the factors of a graph and the weighted sum of the products with
one factor differentiated have integrals adding up to zero.  Boundary points may meet where the
factors stay smooth or a boundary field vanishes.

## Main results

* `BVBFV.configurationIntegral_graph_stokes`

This file contains lemmas and auxiliary definitions only.
-/

open Function Set Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {k q : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}
  {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}

/-- The factors of a graph multiplied in one degree. -/
def graphForm (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (q : ℕ) (x : Fin k → M)
    (y : Fin (boundaryCount G l) → N) :
    ConfigurationVector n k (boundaryCount G l) [⋀^Fin q]→L[ℝ] ℝ :=
  wedgeForm q ((graphSlots V G τ l P).map fun s => (⟨slotDegree P s, slotFormAt P x y s⟩ :
    HomForm (ConfigurationVector n k (boundaryCount G l))))

/-- Read in a product of charts this is the product of the factors read there. -/
theorem configurationReading_graphForm (c : Fin k → M) (e : Fin (boundaryCount G l) → N) :
    configurationReading (graphForm P q) c e = graphReading P c e q :=
  rfl

/-- The differential of the product of the factors is given by the Leibniz rule. -/
theorem configurationDifferential_graphForm {x : Fin k → M} {y : Fin (boundaryCount G l) → N}
    (hreg : GraphRegularAt P x y) (hx : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v))
    (hdeg : slotDegreeSum P (graphSlots V G τ l P) = q)
    (w : Fin (q + 1) → ConfigurationVector n k (boundaryCount G l)) :
    configurationDifferential (graphForm P q) x y w =
      ∑ i : Fin (graphSlots V G τ l P).length,
        (-1 : ℝ) ^ slotDegreeSum P ((graphSlots V G τ l P).take i) *
          wedgeValue
            (((graphSlots V G τ l P).map fun s => (⟨slotDegree P s, slotFormAt P x y s⟩ :
                HomForm (ConfigurationVector n k (boundaryCount G l)))).set i
              ⟨slotDegree P ((graphSlots V G τ l P).get i) + 1,
                slotDifferentialAt P x y ((graphSlots V G τ l P).get i)⟩) w := by
  obtain ⟨h1, h2⟩ := points_configurationCoordinates (n := n) x y
  rw [configurationDifferential, configurationReading_graphForm,
    extDeriv_graphReading (isInteriorCoordinate_configurationCoordinates y hx)
      (by rw [h1, h2]; exact hreg) hdeg w, h1, h2, chartTangent_configurationCoordinates]
  rfl

/-- The product of the factors is smooth where a boundary field vanishes nearby. -/
theorem contDiffAt_graphReading_of_eventually_zero {c : Fin k → M}
    {e : Fin (boundaryCount G l) → N} {u : ConfigurationVector n k (boundaryCount G l)}
    (hu : IsInteriorCoordinate c e u) (b : Fin (boundaryCount G l))
    (hb : ∀ᶠ z in nhds (configurationBoundaryPoint e u b),
      boundaryFieldForm (G := G) (l := l) b z = 0) :
    ContDiffAt ℝ ∞ (graphReading P c e q) u := by
  refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
  filter_upwards [(contMDiffAt_configurationBoundaryPoint hu b).continuousAt.eventually hb]
    with u' hu'
  ext w
  rw [graphReading, ContinuousAlternatingMap.compContinuousLinearMap_apply, wedgeForm_apply,
    wedgeValue_eq_zero_of_mem (q := slotDegree P (Sum.inl (Sum.inr b)))]
  · rfl
  · refine List.mem_map.2 ⟨Sum.inl (Sum.inr b), by simp [graphSlots], Sigma.ext rfl (heq_of_eq ?_)⟩
    ext v
    simp only [slotFormAt, hu']
    rfl

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}

/-- **Integration by parts for the integrand of a graph** against a weight which vanishes near
every configuration with equal bulk points or a bulk point on the boundary. -/
theorem configurationIntegral_graph_stokes
    (hreg : ∀ x y, Injective x → Injective y → (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) →
      GraphRegularAt P x y)
    (hmeet : ∀ x y, n ≠ 0 → Injective x → ¬Injective y →
      (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) →
      GraphRegularAt P x y ∨
        ∃ b, ∀ᶠ z in nhds (y b), boundaryFieldForm (G := G) (l := l) b z = 0)
    (φ : (Fin k → M) → (Fin (boundaryCount G l) → N) → ℝ)
    (dφ : (Fin k → M) → (Fin (boundaryCount G l) → N) →
      ConfigurationVector n k (boundaryCount G l) →L[ℝ] ℝ)
    (hφ0 : ∀ p ∈ tsupport (uncurry φ), Injective p.1 ∧ (n = 0 → Injective p.2) ∧
      ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (p.1 v))
    (hφ : ∀ (c : Fin k → M) (e : Fin (boundaryCount G l) → N)
      (u : ConfigurationVector n k (boundaryCount G l)), IsInteriorCoordinate c e u →
      ContDiffAt ℝ 1 (fun u => φ (configurationBulkPoint c u) (configurationBoundaryPoint e u)) u)
    (hdφ : ∀ x y, (∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x v)) →
      HasFDerivAt (fun u => φ (configurationBulkPoint x u) (configurationBoundaryPoint y u))
        (dφ x y) (configurationCoordinates x y))
    (hdeg : slotDegreeSum P (graphSlots V G τ l P) = q)
    (hq : q + 1 = k * (n + 1) + boundaryCount G l * n) :
    let F := fun x y (w : Fin (k * (n + 1) + boundaryCount G l * n) →
        ConfigurationVector n k (boundaryCount G l)) =>
      (wedgeValue ((⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ
          (ConfigurationVector n k (boundaryCount G l)) ℝ (0 : Fin 1) (dφ x y)⟩ ::
        (graphSlots V G τ l P).map fun s => ⟨slotDegree P s, slotFormAt P x y s⟩) :
          List (HomForm (ConfigurationVector n k (boundaryCount G l)))) w : ℂ) +
      (φ x y : ℂ) * ((∑ i : Fin (graphSlots V G τ l P).length,
        (-1 : ℝ) ^ slotDegreeSum P ((graphSlots V G τ l P).take i) *
          wedgeValue
            (((graphSlots V G τ l P).map fun s => (⟨slotDegree P s, slotFormAt P x y s⟩ :
                HomForm (ConfigurationVector n k (boundaryCount G l)))).set i
              ⟨slotDegree P ((graphSlots V G τ l P).get i) + 1,
                slotDifferentialAt P x y ((graphSlots V G τ l P).get i)⟩) w : ℝ) : ℂ)
    IsConfigurationIntegrable oM oN F ∧ configurationIntegral oM oN F = 0 := by
  intro F
  have hη : ∀ c e u, IsInteriorCoordinate c e u → Injective (configurationBulkPoint c u) →
      (n = 0 → Injective (configurationBoundaryPoint e u)) →
      ContDiffAt ℝ 1 (configurationReading (graphForm P q) c e) u := fun c e u hu hx hy => by
    have hi := fun v => isInteriorPoint_symm_of_pos (hu.1 v).1 (hu.1 v).2
    refine ContDiffAt.of_le ?_ (WithTop.coe_le_coe.2 le_top : (1 : WithTop ℕ∞) ≤ ∞)
    by_cases hy' : Injective (configurationBoundaryPoint e u)
    · exact contDiffAt_graphReading hu (hreg _ _ hx hy' hi) q
    · rcases hmeet _ _ (fun hn => hy' (hy hn)) hx hy' hi with h | ⟨b, hb⟩
      · exact contDiffAt_graphReading hu h q
      · exact contDiffAt_graphReading_of_eventually_zero hu b hb
  obtain ⟨hi, he⟩ := configurationIntegral_smul_stokes (oM := oM) (oN := oN) φ dφ hφ0 hφ hdφ hη
    hq (Dη := fun x y w => ∑ i : Fin (graphSlots V G τ l P).length,
      (-1 : ℝ) ^ slotDegreeSum P ((graphSlots V G τ l P).take i) *
        wedgeValue
          (((graphSlots V G τ l P).map fun s => (⟨slotDegree P s, slotFormAt P x y s⟩ :
              HomForm (ConfigurationVector n k (boundaryCount G l)))).set i
            ⟨slotDegree P ((graphSlots V G τ l P).get i) + 1,
              slotDifferentialAt P x y ((graphSlots V G τ l P).get i)⟩) w)
    fun x y hx hy hxi w => by
      rw [configurationDifferential_graphForm (hreg x y hx hy hxi) hxi hdeg]
      exact Finset.sum_congr rfl fun i _ =>
        congrArg _ (wedgeValue_congr_cast _ hq w)
  have hcongr := configurationIntegral_congr (oM := oM) (oN := oN) (F := F)
    (F' := fun x y w => (wedgeAt (ContinuousAlternatingMap.ofSubsingleton ℝ
        (ConfigurationVector n k (boundaryCount G l)) ℝ (0 : Fin 1) (dφ x y)) (graphForm P q x y)
          (w ∘ Fin.cast ((Nat.add_comm 1 q).trans hq)) : ℂ) +
      (φ x y : ℂ) * ((∑ i : Fin (graphSlots V G τ l P).length,
        (-1 : ℝ) ^ slotDegreeSum P ((graphSlots V G τ l P).take i) *
          wedgeValue
            (((graphSlots V G τ l P).map fun s => (⟨slotDegree P s, slotFormAt P x y s⟩ :
                HomForm (ConfigurationVector n k (boundaryCount G l)))).set i
              ⟨slotDegree P ((graphSlots V G τ l P).get i) + 1,
                slotDifferentialAt P x y ((graphSlots V G τ l P).get i)⟩) w : ℝ) : ℂ))
    fun x y _ _ _ w => by
      simp only [F]
      rw [wedgeValue_cons_wedgeForm _ _ (M := q) ?_ ((Nat.add_comm 1 q).trans hq) w]
      · rfl
      · rw [degreeSum_map, ← hdeg]
        rfl
  exact ⟨hcongr.1.2 hi, hcongr.2.trans he⟩

end BVBFV
