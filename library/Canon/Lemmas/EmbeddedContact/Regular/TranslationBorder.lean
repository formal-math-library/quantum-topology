/-
Translation borders of families with one curve of index one, for regular structures.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.VerticalCurves
import Canon.Lemmas.EmbeddedContact.Regular.Basic
import Canon.Lemmas.EmbeddedContact.Regular.CurveIndex
import Canon.Lemmas.EmbeddedContact.Regular.Cylinder
import Canon.Lemmas.EmbeddedContact.Regular.Vertical
import Canon.Lemmas.FloerApplications.Taubes.Signs.NormalFramings

/-!
# Translation borders for regular structures

The sign of a current is given by a translation border of the normal operator of its components. For
a regular structure it exists if one component is an immersed curve of index one and the others are
cylinders over closed orbits.

## Main result

* `EmbeddedContact.IsRegularStructure.exists_isTranslationBorder`
-/

open EmbeddedContact Filter Manifold3 Set Topology FarFloer.Taubes
open SingularInstanton (Border)
open scoped ContDiff Manifold

noncomputable section

universe u

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M}

/-- A curve which is tangent to the translations is a cylinder over a closed orbit. -/
theorem Parametrisation.IsCurve.isOrbitCylinder_of_translationField
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hv : v.IsCurve α J) (h : translationField α J (fun _ : Unit => v) = 0) :
    IsOrbitCylinder α v := by
  have := hv.2.1
  obtain ⟨z₀, hz₀, -⟩ := hv.2.2.2.2.2.2.2
  refine hv.isOrbitCylinder hα hJ hz₀ ?_
  filter_upwards [v.punctures.finite_toSet.isClosed.isOpen_compl.mem_nhds hz₀] with z hz
  refine isVerticalAt_of_normalPart_eq_zero hα hJ (hv.2.2.2.2.2.1 z hz) ?_
  have h2 : translationField α J (fun _ : Unit => v) () z = 0 := by rw [h]; rfl
  rwa [translationField, if_neg fun h3 => hz (Finset.mem_coe.2 h3)] at h2

variable {ι : Type*} {u : ι → Parametrisation M}

/-- **Translation borders exist** for families of one immersed curve of index one and of cylinders,
if the structure is regular. -/
theorem IsRegularStructure.exists_isTranslationBorder
    (h : IsRegularStructure α J) (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hu : ∀ k, (u k).IsCurve α J)
    (hi : ∀ k, ∀ z ∈ (u k).interior, Function.Injective (curveDeriv (u k) z)) {k₀ : ι}
    (h0 : ¬ IsOrbitCylinder α (u k₀)) (h1 : HasCurveIndex α J (u k₀) 1)
    (hc : ∀ k ≠ k₀, IsOrbitCylinder α (u k)) : ∃ b, IsTranslationBorder α J u b := by
  classical
  have hJ := h.isCompatibleStructure
  obtain ⟨f, hf⟩ := exists_isFraming_normalOperator (ι := Unit) (u := fun _ => u k₀)
    (b := fun _ _ => 0) hα hn hJ (fun _ => hu k₀) (fun _ => hi k₀) (fun _ => contMDiffOn_const)
    fun _ p _ => ⟨0, .of_forall fun _ => rfl⟩
  have h2 := h1.eq_sub hα hn hJ (hu k₀) (hi k₀) hf
  obtain ⟨⟨m', n', ψ, Q, A⟩, hm, hn', ⟨-, hQ, hadd, hsmul, hsol⟩, hpos⟩ :=
    FarFloer.Taubes.exists_isTranslationBorder hα hn hJ
      (fun _ => hu k₀) (fun _ => hi k₀) (h.exists_normalOperator_eq _ (hu k₀) h0 (hi k₀) h1) hf
      (by omega) fun h3 => h0 ((hu k₀).isOrbitCylinder_of_translationField hα hJ h3)
  change m' = 0 at hm
  change n' = 1 at hn'
  subst hm hn'
  refine ⟨⟨0, 1, Fin.elim0, fun η => Q fun _ => η k₀, 0⟩, rfl, rfl,
    ⟨fun j => j.elim0, fun i => ?_, fun η hη ζ hζ => ?_, fun c η hη => ?_, fun g hg y => ?_⟩,
    fun i => hpos i⟩
  · obtain ⟨k, z, hz, w, hw⟩ := hQ i
    exact ⟨k₀, z, hz, w, funext fun η => congrFun hw fun _ => η k₀⟩
  · exact hadd _ (mem_normalSections.1 hη k₀) _ (mem_normalSections.1 hζ k₀)
  · exact hsmul c _ (mem_normalSections.1 hη k₀)
  · obtain ⟨⟨ξ, x⟩, ⟨hξ, hx⟩, hun⟩ := hsol _ (mem_normalTargets.1 hg k₀) y
    choose ζ hζ hζu using fun k hk => (hc k hk).existsUnique_normalOperator_eq hα hn hJ (hu k)
      (mem_normalTargets.1 hg k)
    let η : SectionAlong u := fun k => if hk : k = k₀ then hk ▸ ξ () else ζ k hk ()
    have hη0 : η k₀ = ξ () := dif_pos rfl
    have hη (k) (hk : k ≠ k₀) : η k = ζ k hk () := dif_neg hk
    have hD (η' : SectionAlong u) (x' : Fin 0 → ℝ) :
        Border.extend (normalOperator α J u 0) Fin.elim0 (fun η => Q fun _ => η k₀) 0 (η', x') =
          (g, y) ↔ normalOperator α J u 0 η' = g ∧ (Q fun _ => η' k₀) = y := by
      simp [Border.extend]
    have hD' (ξ' : SectionAlong fun _ : Unit => u k₀) (x' : Fin 0 → ℝ) :
        Border.extend (normalOperator α J (fun _ : Unit => u k₀) 0) ψ Q A (ξ', x') =
          ((fun _ => g k₀), y) ↔
            normalOperator α J (fun _ : Unit => u k₀) 0 ξ' = (fun _ => g k₀) ∧ Q ξ' = y := by
      have h4 : A.mulVec x' = 0 := funext fun i => by simp [Matrix.mulVec, dotProduct]
      simp [Border.extend, h4]
    refine ⟨(η, x), ⟨mem_normalSections.2 fun k => ?_, (hD _ _).2 ⟨funext fun k => ?_, ?_⟩⟩, ?_⟩
    · change (fun _ => η k) ∈ _
      by_cases hk : k = k₀
      · subst hk
        rw [hη0]
        exact hξ
      · rw [hη k hk]
        exact (hζ k hk).1
    · change normalOperator α J (fun _ : Unit => u k) 0 (fun _ => η k) () = g k
      by_cases hk : k = k₀
      · subst hk
        rw [hη0]
        exact congrFun ((hD' _ _).1 hx).1 ()
      · rw [hη k hk]
        exact congrFun (hζ k hk).2 ()
    · rw [hη0]
      exact ((hD' _ _).1 hx).2
    · rintro ⟨η', x'⟩ ⟨hη', hx'⟩
      obtain ⟨h5, h6⟩ := (hD _ _).1 hx'
      refine Prod.ext (funext fun k => ?_) (Subsingleton.elim _ _)
      change η' k = η k
      by_cases hk : k = k₀
      · subst hk
        rw [hη0]
        exact congrFun (congrArg Prod.fst (hun ((fun _ => η' k), x')
          ⟨mem_normalSections.1 hη' k, (hD' _ _).2 ⟨funext fun _ => congrFun h5 k, h6⟩⟩)) ()
      · rw [hη k hk]
        exact congrFun (hζu k hk _ ⟨mem_normalSections.1 hη' k, funext fun _ => congrFun h5 k⟩) ()

end EmbeddedContact
