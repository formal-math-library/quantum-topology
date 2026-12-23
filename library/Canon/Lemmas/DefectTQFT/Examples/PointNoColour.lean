import Canon.Lemmas.Bordism.Colouring
import Canon.Lemmas.DefectTQFT.Examples.PointOrbifold
import Canon.Lemmas.DefectTQFT.Examples.PointVanishing

/-!
# An orbifold whose cylinders are no identities

The orbifold of the theory that vanishes at points is the colouring theory without colours: it
has no state on a manifold that is not empty, while the defect theory has one on each decorated
triangulation.

## Main results

* `DefectTQFT.PointModel.isOrbifoldTheory_noColour`: the orbifold.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Finset

noncomputable section

namespace DefectTQFT.PointModel

open StratifiedComplex

attribute [local instance] ColourModel.fintypeColouring ColourModel.uniqueEmptyState

variable {k : Type} [Field k]

variable {X Y : BordismB.ClosedOrientedManifold 0} {W : BordismB X Y}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}

/-- A triangulated bordism with a point of a manifold has an edge. -/
theorem exists_edge (t : BordismTriangulation W τ₁ τ₂) [Nonempty W.carrier] :
    ∃ e : t.toTriangulation.Simplex 1, e.1.card = 2 := by
  obtain ⟨z, -⟩ := t.toTriangulation.toHomeomorph.surjective (Classical.arbitrary W.carrier)
  obtain ⟨s, hs, -⟩ := Set.mem_iUnion₂.1 z.2
  obtain ⟨a, -⟩ := t.toTriangulation.nonempty_of_mem s hs
  have key : ∃ e, e ∈ t.edgesAt a := by
    by_cases hi : ∃ i, t.inVertex i = a
    · obtain ⟨i, rfl⟩ := hi
      obtain ⟨e, he, -⟩ := t.exists_one_edge.1 i
      exact ⟨e, he ▸ mem_singleton_self e⟩
    by_cases ho : ∃ i, t.outVertex i = a
    · obtain ⟨i, rfl⟩ := ho
      obtain ⟨e, he, -⟩ := t.exists_one_edge.2 i
      exact ⟨e, he ▸ mem_singleton_self e⟩
    push Not at hi ho
    obtain ⟨e, e', -, he, -⟩ := t.exists_two_edges hi ho
    exact ⟨e, he ▸ mem_insert_self e _⟩
  obtain ⟨e, -⟩ := key
  exact ⟨e, e.2.2⟩

/-- A triangulation of a bordism without points has no vertices. -/
theorem vertices_dual_of_isEmpty (t : BordismTriangulation W τ₁ τ₂) [IsEmpty W.carrier] :
    ((lineTuple true).dualBordismComplex t).vertices = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun v hv => ?_
  obtain ⟨s, hs, -⟩ := exists_of_mem_vertices hv
  obtain ⟨a, -⟩ := t.toTriangulation.nonempty_of_mem s hs
  exact IsEmpty.false (t.toTriangulation.toHomeomorph (t.toTriangulation.complex.vertex a))

/-- A manifold has at most one colouring without colours. -/
theorem subsingleton_noColour (M : Type*) [TopologicalSpace M] :
    Subsingleton (LocallyConstant M (Fin 0)) :=
  ⟨fun f _ => LocallyConstant.ext fun x => (f x).elim0⟩

/-- A sum over at most one colouring is its one term. -/
theorem sum_noColour {M : Type*} [TopologicalSpace M] [Fintype (LocallyConstant M (Fin 0))]
    (f : LocallyConstant M (Fin 0) → k) (c : LocallyConstant M (Fin 0)) : ∑ a, f a = f c :=
  have := subsingleton_noColour M
  sum_eq_single c (fun b _ hb => absurd (Subsingleton.elim b c) hb)
    fun h => absurd (mem_univ c) h

variable (k) in
/-- The comparison of a state space of the colouring theory without colours with the value on a
decorated triangulation: the sum over the colourings, times the state. -/
def noColourSum {X : BordismB.ClosedOrientedManifold 0} (τ : OrderedTriangulation X) :
    (LocallyConstant X.carrier (Fin 0) → k) →ₗ[k]
      (ColourModel.State (firstDecoration.obj τ) Unit →₀ k) :=
  letI := Fintype.ofFinite (LocallyConstant X.carrier (Fin 0))
  (∑ c, LinearMap.proj c).smulRight (stateVector k (firstDecoration.obj τ))

theorem noColourSum_apply [Fintype (LocallyConstant X.carrier (Fin 0))]
    (τ : OrderedTriangulation X) (f : LocallyConstant X.carrier (Fin 0) → k) :
    noColourSum k τ f = (∑ c, f c) • stateVector k (firstDecoration.obj τ) := by
  rw [noColourSum, LinearMap.smulRight_apply, LinearMap.sum_apply]
  congr 1
  exact sum_congr (by ext c; simp) fun c _ => rfl

theorem noColourSum_injective (τ : OrderedTriangulation X) :
    Function.Injective (noColourSum k τ) := by
  let := Fintype.ofFinite (LocallyConstant X.carrier (Fin 0))
  intro f g h
  rw [noColourSum_apply, noColourSum_apply] at h
  have h' := congrArg (fun v => v (onlyState (firstDecoration.obj τ))) h
  simp only [stateVector, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same] at h'
  funext c
  rwa [sum_noColour f c, sum_noColour g c] at h'

/-- The comparison carries the map of a bordism to that of its decorated triangulations. -/
theorem noColourSum_comp_colourMap (t : BordismTriangulation W τ₁ τ₂) :
    noColourSum k τ₂ ∘ₗ BordismB.Colouring.colourMap k (Fin 0) W =
      ColourModel.amplitudeMap Unit (noWeight k) (firstDecoration.bordism t).toHom ∘ₗ
        noColourSum k τ₁ := by
  let := Fintype.ofFinite (LocallyConstant X.carrier (Fin 0))
  let := Fintype.ofFinite (LocallyConstant Y.carrier (Fin 0))
  let := Fintype.ofFinite (LocallyConstant W.carrier (Fin 0))
  classical
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, noColourSum_apply, noColourSum_apply, map_smul]
  rcases isEmpty_or_nonempty W.carrier with hW | hW
  · rw [amplitudeMap_stateVector _
      (by rw [firstDecoration.bordism_complex]; exact vertices_dual_of_isEmpty t)]
    congr 1
    let c₀ : LocallyConstant W.carrier (Fin 0) :=
      ⟨fun x => isEmptyElim x, fun _ => by simp [Set.eq_empty_of_isEmpty]⟩
    rw [sum_noColour _ (BordismB.Colouring.resOut W c₀),
      sum_noColour _ (BordismB.Colouring.resIn W c₀), BordismB.Colouring.colourMap,
      LinearMap.spanMap_apply]
    have := subsingleton_noColour W.carrier
    rw [sum_eq_single c₀ (fun b _ hb => absurd (Subsingleton.elim b _) hb)
      (fun hh => absurd (mem_univ _) hh)]
    simp
  · obtain ⟨e, he⟩ := exists_edge t
    have hv : (firstDecoration.bordism t).complex.label {barycentreNumber e.1} =
        some ((lineTuple true).stratum e.1.card (extendSign t.sign e.1)) := by
      rw [firstDecoration.bordism_complex]
      exact label_barycentre e.2.1 (le_of_eq he)
    rw [he] at hv
    rw [amplitudeMap_eq_zero _ hv, LinearMap.zero_apply, smul_zero]
    have hW0 : IsEmpty (LocallyConstant W.carrier (Fin 0)) :=
      ⟨fun c => (c (Classical.arbitrary W.carrier)).elim0⟩
    have hz : BordismB.Colouring.colourMap k (Fin 0) W f = 0 := by
      funext ψ
      rw [BordismB.Colouring.colourMap, LinearMap.spanMap_apply]
      simp [univ_eq_empty]
    simp [hz]

/-- The colouring theory without colours is the orbifold of the vanishing theory. -/
theorem isOrbifoldTheory_noColour :
    IsOrbifoldTheory (vanishingDatum k) (BordismB.colouringTQFT k (Fin 0) 0) := by
  have hfix : ∀ {X : BordismB.ClosedOrientedManifold 0} {τ τ' : OrderedTriangulation X}
      {W : BordismB X X} (t : BordismTriangulation W τ τ'), BordismB.Hom.mk W = 𝟙 X →
      ColourModel.amplitudeMap Unit (noWeight k) (firstDecoration.bordism t).toHom ∘ₗ
        noColourSum k τ = noColourSum k τ' := by
    intro X τ τ' W t hW
    rw [← noColourSum_comp_colourMap t]
    have e := congrArg ModuleCat.Hom.hom (congrArg (BordismB.Colouring.functor k (Fin 0) 0).map hW)
    rw [CategoryTheory.Functor.map_id] at e
    rw [show BordismB.Colouring.colourMap k (Fin 0) W = LinearMap.id from e, LinearMap.comp_id]
  refine ⟨firstDecoration, fun τ => ModuleCat.ofHom (noColourSum k τ), ?_, ?_, ?_, ?_, ?_⟩
  · intro X τ W t hW
    refine ⟨noColourSum_injective τ, ?_⟩
    show LinearMap.range (noColourSum k τ) =
      LinearMap.range (ColourModel.amplitudeMap Unit (noWeight k) (firstDecoration.bordism t).toHom)
    refine le_antisymm ?_ ?_
    · rw [← hfix t hW]
      exact LinearMap.range_comp_le_range _ _
    · rintro _ ⟨v, rfl⟩
      rcases isEmpty_or_nonempty W.carrier with hW' | hW'
      · let := Fintype.ofFinite (LocallyConstant X.carrier (Fin 0))
        have : IsEmpty X.carrier := ⟨fun x => isEmptyElim (W.inEnd x)⟩
        let c₀ : LocallyConstant X.carrier (Fin 0) :=
          ⟨fun x => isEmptyElim x, fun _ => by simp [Set.eq_empty_of_isEmpty]⟩
        have hv : v = v (onlyState _) • stateVector k (firstDecoration.obj τ) := by
          refine Finsupp.ext fun φ => ?_
          obtain rfl := Subsingleton.elim φ (onlyState _)
          simp [stateVector]
        rw [hv, map_smul, amplitudeMap_stateVector _
          (by rw [firstDecoration.bordism_complex]; exact vertices_dual_of_isEmpty t)]
        refine ⟨fun _ => v (onlyState _), ?_⟩
        rw [noColourSum_apply, sum_noColour _ c₀]
      · obtain ⟨e, he⟩ := exists_edge t
        have hv : (firstDecoration.bordism t).complex.label {barycentreNumber e.1} =
            some ((lineTuple true).stratum e.1.card (extendSign t.sign e.1)) := by
          rw [firstDecoration.bordism_complex]
          exact label_barycentre e.2.1 (le_of_eq he)
        rw [he] at hv
        rw [amplitudeMap_eq_zero _ hv, LinearMap.zero_apply]
        exact zero_mem _
  · intro X τ τ' W t hW
    exact ModuleCat.hom_ext (hfix t hW)
  · intro X Y W τ₁ τ₂ t
    exact ModuleCat.hom_ext (noColourSum_comp_colourMap t)
  · intro σ
    refine ⟨obj_unit σ, ModuleCat.hom_ext (LinearMap.ext_ring ?_)⟩
    let := Fintype.ofFinite (LocallyConstant
      (BordismB.ClosedOrientedManifold.empty 0).carrier (Fin 0))
    obtain ⟨c₀, -⟩ := BordismB.Colouring.exists_forall_eq_empty 0 (Fin 0)
    show noColourSum k σ (fun _ => (1 : k)) =
      ColourModel.amplitudeMap Unit (noWeight k) (eqToHom (obj_unit σ))
        (Finsupp.single (default : ColourModel.State (DefectObj.empty pointData) Unit) 1)
    rw [Subsingleton.elim (default : ColourModel.State (DefectObj.empty pointData) Unit)
      (onlyState _)]
    refine Eq.trans ?_ (amplitudeMap_eqToHom (obj_unit σ)).symm
    exact (noColourSum_apply σ _).trans
      ((congrArg (· • _) (sum_noColour _ c₀)).trans (one_smul k _))
  · intro X Y τ₁ τ₂ τ f₁ f₂ h
    obtain ⟨hf, hN⟩ := obj_complex_sum h
    refine ⟨hf, hN, ModuleCat.hom_ext (TensorProduct.ext' fun f g => ?_)⟩
    let := Fintype.ofFinite (LocallyConstant X.carrier (Fin 0))
    let := Fintype.ofFinite (LocallyConstant Y.carrier (Fin 0))
    let := Fintype.ofFinite (LocallyConstant (X ⊗ Y).carrier (Fin 0))
    have key : ∀ (f : LocallyConstant X.carrier (Fin 0) → k)
        (g : LocallyConstant Y.carrier (Fin 0) → k),
        noColourSum k τ (BordismB.Colouring.tensorMap k (Fin 0) X Y (f ⊗ₜ g)) =
          ColourModel.amplitudeMap Unit (noWeight k)
            (DefectObj.renameHom (sumBarycentre f₁ f₂) hf hN)
            (ColourModel.pairVectors Unit (firstDecoration.obj τ₁) (firstDecoration.obj τ₂)
              (noColourSum k τ₁ f ⊗ₜ noColourSum k τ₂ g)) := by
      intro f g
      have hsum : (∑ c : LocallyConstant (X ⊗ Y).carrier (Fin 0),
          BordismB.Colouring.tensorMap k (Fin 0) X Y (f ⊗ₜ g) c) = (∑ a, f a) * ∑ b, g b := by
        rw [sum_mul_sum, ← Fintype.sum_prod_type']
        exact Fintype.sum_equiv (BordismB.Colouring.sumEquiv (Fin 0) X Y) _ _ fun c => rfl
      rw [noColourSum_apply, noColourSum_apply, noColourSum_apply, hsum]
      simp only [stateVector, Finsupp.smul_single, smul_eq_mul, mul_one,
        ColourModel.pairVectors_single]
      rw [← mul_one ((∑ a, f a) * ∑ b, g b), ← smul_eq_mul, ← Finsupp.smul_single,
        ← Finsupp.smul_single, map_smul]
      congr 1
      refine Eq.trans ?_
        (ColourModel.amplitudeMap_renameHom (k := k) Unit (noWeight k) hf hN _).symm
      exact congrArg (Finsupp.single · (1 : k)) (Subsingleton.elim _ _)
    exact key f g

end DefectTQFT.PointModel

end
