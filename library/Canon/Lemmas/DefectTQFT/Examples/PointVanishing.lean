import Canon.Lemmas.DefectTQFT.Examples.Plane.Theory
import Canon.Lemmas.DefectTQFT.Examples.PointDatum
import Canon.Lemmas.DefectTQFT.Examples.PointDecoration

/-!
# A theory of points on lines that vanishes at points

The theory with one state on every object and weight zero at every point kills each bordism with
a point.  The first label on lines is an orbifold datum for it, as each side of a move has a
point.

## Main definitions

* `DefectTQFT.PointModel.vanishingTheory`: the defect theory.
* `DefectTQFT.PointModel.vanishingDatum`: its orbifold datum.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Finset

noncomputable section

namespace DefectTQFT.PointModel

open StratifiedComplex

attribute [local instance] ColourModel.fintypeColouring ColourModel.uniqueEmptyState

variable (k : Type) [Field k]

/-- One state on every object and weight zero at every point. -/
abbrev vanishingTheory : DefectObj pointData ⥤ ModuleCat.{0} k :=
  ColourModel.theory (D := pointData) Unit fun _ => (0 : k)

instance subsingleton_state (M : DefectObj pointData) :
    Subsingleton (ColourModel.State M Unit) :=
  ⟨fun _ _ => ColourModel.Colouring.ext (funext fun _ => rfl)⟩

/-- The one state of an object. -/
def onlyState (M : DefectObj pointData) : ColourModel.State M Unit :=
  ColourModel.State.ofFun M fun _ => ()

/-- The vector of the one state. -/
def stateVector (M : DefectObj pointData) : ColourModel.State M Unit →₀ k :=
  Finsupp.single (onlyState M) 1

variable {k}

/-- The weight of every point. -/
abbrev noWeight (k : Type) [Field k] : pointData.Label 0 → k := fun _ => 0

/-- A bordism with a point has the amplitude zero. -/
theorem amplitudeMap_eq_zero {M N : DefectObj pointData} (B : DefectBordism M N) {v : ℕ}
    {y : pointData.Label 0} (hv : B.complex.label {v} = some ⟨0, y⟩) :
    ColourModel.amplitudeMap Unit (noWeight k) B.toHom = 0 := by
  have hv' : B.toPrebordism.complex.label {v} = some ⟨0, y⟩ := hv
  have hw : ColourModel.pointWeight (noWeight k) B.toPrebordism.complex = 0 := by
    refine prod_eq_zero (i := v) (B.complex.finite_vertices.mem_toFinset.2 ?_) ?_
    · show (B.complex.label {v}).isSome = true
      rw [hv]
      rfl
    · rw [hv', ColourModel.weightAt_zero]
  refine Finsupp.basisSingleOne.ext fun φ => ?_
  rw [Finsupp.coe_basisSingleOne, ColourModel.amplitudeMap_single, LinearMap.zero_apply]
  refine sum_eq_zero fun ψ _ => ?_
  rw [ColourModel.amplitudeHom_toHom, ColourModel.amplitude, hw, zero_mul, Finsupp.single_zero]

/-- A bordism without vertices carries the state to the state. -/
theorem amplitudeMap_stateVector {M N : DefectObj pointData} (B : DefectBordism M N)
    (h : B.complex.vertices = ∅) :
    ColourModel.amplitudeMap Unit (noWeight k) B.toHom (stateVector k M) = stateVector k N := by
  classical
  have hone : ColourModel.numColourings B.toPrebordism (onlyState M) (onlyState N) = 1 := by
    refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun _ _ => Subtype.ext
      (ColourModel.Colouring.ext (funext fun _ => rfl))⟩, ?_⟩
    exact ⟨⟨⟨fun _ => (), fun _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩⟩
  rw [stateVector, ColourModel.amplitudeMap_single, sum_eq_single (onlyState N)
    (fun ψ _ hψ => absurd (Subsingleton.elim ψ _) hψ) (fun hh => absurd (mem_univ _) hh),
    ColourModel.amplitudeHom_toHom, ColourModel.amplitude, hone, Nat.cast_one, mul_one]
  refine congrArg (Finsupp.single (onlyState N)) (prod_eq_one fun v hv => ?_)
  exact absurd (B.complex.finite_vertices.mem_toFinset.1 hv) (by rw [h]; exact id)

/-- An equality of objects carries the state to the state. -/
theorem amplitudeMap_eqToHom {M N : DefectObj pointData} (h : M = N) :
    ColourModel.amplitudeMap Unit (noWeight k) (eqToHom h) (stateVector k M) =
      stateVector k N := by
  subst h
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((vanishingTheory k).map_id M)) _

variable (k) in
/-- The first label on lines is an orbifold datum: every side of a move has a point. -/
def vanishingDatum : OrbifoldDatum (vanishingTheory k) where
  toOrbifoldLabels := lineTuple true
  isModelledAt ε v hv := isModelledAt_sphere ε hv
  map_move S hne huniv ε := by
    have h : (𝟙_ (DefectObj pointData)).complex.vertices = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => Bool.false_ne_true h
    obtain ⟨h₁, h₂⟩ := endsAt_moves S hne huniv ε
    obtain ⟨B, hB, hBo⟩ := exists_bordism_seam (q := false) h₁ _ h
    obtain ⟨B', hB', hBo'⟩ := exists_bordism_seam (q := false) h₂ _ h
    refine ⟨_, B, B', rfl, hB, fun v _ => congrFun hBo v, hB', fun v _ => congrFun hBo' v, ?_⟩
    have point : ∀ (T : Finset (Fin 3)) (η : ℤˣ), T.Nonempty →
        ∃ v y, ((lineTuple true).ballComplex T η).label {v} = some ⟨0, y⟩ := by
      rintro T η ⟨i, hi⟩
      have hface : (univ.erase i : Finset (Fin 3)) ∈ (simplexBoundaryBall 1 T).faces :=
        ⟨card_pos.1 (by simp), i, hi, notMem_erase i univ⟩
      have hc : (univ.erase i : Finset (Fin 3)).card = 2 := by simp
      refine ⟨barycentreNumber (univ.erase i : Finset (Fin 3)), ?_⟩
      rw [ballComplex_eq, label_barycentre hface (by omega), hc]
      exact ⟨_, rfl⟩
    obtain ⟨v, y, hv⟩ := point S ε hne
    obtain ⟨v', y', hv'⟩ := point Sᶜ (-ε)
      (by rwa [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff])
    rw [show (vanishingTheory k).map B.toHom = ModuleCat.ofHom _ from rfl,
      amplitudeMap_eq_zero B (hB ▸ hv)]
    show _ = ModuleCat.ofHom _
    rw [amplitudeMap_eq_zero B' (hB' ▸ hv')]

end DefectTQFT.PointModel

end
