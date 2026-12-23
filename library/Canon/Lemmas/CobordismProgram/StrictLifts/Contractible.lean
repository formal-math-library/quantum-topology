import Canon.Lemmas.CobordismProgram.StrictLifts.HomotopyEquivalence

/-!
# The bundle maps of a submanifold to the universal bundle form a contractible space

The Gauss map of a smooth family of `d`-manifolds has one lift through the identity of `BO(d)`.  So
the bundle maps from the tangent bundle of a submanifold to the universal bundle `γ_d` deform to
one of them.

## Main definitions

* `CobordismProgram.StrictLifts.bundleMaps θ M`: the space of the bundle maps of a submanifold.

## Main results

* `CobordismProgram.IsFamily.existsUnique_isLift`: the lift through the identity is unique.
* `CobordismProgram.StrictLifts.exists_homotopy_const`: the bundle maps to `γ_d` are contractible.
-/

open Bundle CategoryTheory HigherBord Simplicial TopCat
open scoped unitInterval

noncomputable section

namespace CobordismProgram

variable {r k l d : ℕ} {Ω : Set ((Fin k → ℝ) × ExtSimplex l)} {M : Set (Total r k l)}
  {X : Type} [TopologicalSpace X] {θ : C(X, infiniteGrassmannian d)}

open StrictLifts

namespace IsFamily

/-- A lift of the Gauss map gives a bundle map that sends each vertical vector to itself. -/
theorem exists_isBundleMap (hM : IsFamily d Ω M) (g : C(M, X)) (hg : ∀ x, θ (g x) = hM.gaussMap x) :
    ∃ f : verticalBundle M → TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ),
      IsBundleMap (EuclideanSpace ℝ (Fin d)) M f ∧ ∀ q, (f q).proj = g ⟨q.1.1, q.2.1⟩ ∧
        TangentialFibre.vec (f q).snd = placeFinite r k q.1.2 := by
  let L (x : M) : verticalSpace M x.1 ≃ₗ[ℝ] (θ (g x)).1 :=
    (Submodule.equivMapOfInjective _ (placeFinite_injective r k) _).trans
      (.ofEq _ _ (congrArg Subtype.val (hg x).symm))
  let f (q : verticalBundle M) : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) :=
    ⟨g ⟨q.1.1, q.2.1⟩, L ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩⟩
  refine ⟨f, ⟨continuous_induced_rng.2 ?_, fun x ↦ ⟨g x, L x, fun v ↦ rfl⟩⟩, fun q ↦ ⟨rfl, rfl⟩⟩
  refine (g.continuous.comp (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val)
    _)).prodMk (continuous_pi fun n ↦ ?_)
  exact (LinearMap.continuous_of_finiteDimensional (Finsupp.lapply n ∘ₗ placeFinite r k)).comp
    (continuous_snd.comp continuous_subtype_val)

/-- A bundle map that sends each vertical vector to itself lies over a lift of the Gauss map. -/
theorem apply_proj_eq_gaussMap (hM : IsFamily d Ω M)
    {f : verticalBundle M → TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)}
    (hf : IsBundleMap (EuclideanSpace ℝ (Fin d)) M f)
    (h : ∀ q, TangentialFibre.vec (f q).snd = placeFinite r k q.1.2) (q : verticalBundle M) :
    θ (f q).proj = hM.gaussMap ⟨q.1.1, q.2.1⟩ := by
  obtain ⟨b, L, hL, -⟩ := hM.exists_equiv hf
  rw [(hL ⟨q.1.1, q.2.1⟩ q.1.2 q.2.2).1]
  refine (eq_of_coe_eq (.refl ℝ _) (L ⟨q.1.1, q.2.1⟩) ?_).symm
  rintro ⟨_, v, hv, rfl⟩
  exact (h _).symm.trans (hL ⟨q.1.1, q.2.1⟩ v hv).2

/-- **Without further structure the lift is unique**: through the identity of `BO(d)` the Gauss map
of a smooth family has exactly one lift. -/
theorem existsUnique_isLift (hM : IsFamily d Ω M) :
    ∃! f : verticalBundle M → TotalSpace (EuclideanSpace ℝ (Fin d))
      (TangentialFibre (.id (infiniteGrassmannian d))),
        IsBundleMap (EuclideanSpace ℝ (Fin d)) M f ∧ IsLift (bundleGraph f) := by
  obtain ⟨f, hf, h⟩ := hM.exists_isBundleMap (θ := .id _) hM.gaussMap fun _ ↦ rfl
  refine ⟨f, ⟨hf, ?_⟩, fun f' ⟨hf', h'⟩ ↦ funext fun q ↦ ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact congrArg DFunLike.coe (h q).2
  · have hv : ∀ q, TangentialFibre.vec (f' q).snd = placeFinite r k q.1.2 :=
      fun q ↦ DFunLike.coe_injective (h' _ ⟨q, rfl⟩)
    exact ext_total ((hM.apply_proj_eq_gaussMap hf' hv q).trans (h q).1.symm)
      ((hv q).trans (h q).2.symm)

end IsFamily

namespace StrictLifts

/-- Lifts through the identity of the Gauss maps of one family agree. -/
theorem IsLift.subset {G G' : Set (GraphInf (EuclideanSpace ℝ (Fin d))
      (TangentialFibre (.id (infiniteGrassmannian d))) k l)} (hl : IsLift G) (hl' : IsLift G')
    (hG : IsStructuredFamily _ _ d Ω G) (hG' : IsStructuredFamily _ _ d Ω G')
    (h : (fun z ↦ z.1.1) '' G = (fun z ↦ z.1.1) '' G') : G ⊆ G' := fun z hz ↦ by
  obtain ⟨U₁, hU₁, hs₁, r₁, M₁, f₁, hM₁, hf₁, e₁⟩ := hG z.1.1.2.2
  obtain ⟨U₂, hU₂, hs₂, r₂, M₂, f₂, hM₂, hf₂, e₂⟩ := hG' z.1.1.2.2
  have hO : IsOpen (Prod.snd ⁻¹' (U₁ ∩ U₂) : Set ((Fin k → ℝ) × ExtSimplex l)) :=
    (hU₁.inter hU₂).preimage continuous_snd
  obtain ⟨P₁, p₁, hP₁, hp₁, c₁⟩ := IsStructuredFamily.exists_inter hM₁ hf₁ hO
  obtain ⟨P₂, p₂, hP₂, hp₂, c₂⟩ := IsStructuredFamily.exists_inter hM₂ hf₂ hO
  obtain ⟨N₁, g₁, hN₁, hg₁, d₁⟩ :=
    IsStructuredFamily.exists_isFamily_ge hP₁ hp₁ _ (le_max_left r₁ r₂)
  obtain ⟨N₂, g₂, -, hg₂, d₂⟩ :=
    IsStructuredFamily.exists_isFamily_ge hP₂ hp₂ _ (le_max_right r₁ r₂)
  have h₁ : bundleGraph g₁ = G ∩ (fun z ↦ z.1.1) ⁻¹' {x | x.2.2 ∈ U₁ ∩ U₂} := by
    rw [d₁, c₁, e₁, Set.inter_assoc]
    exact congrArg (G ∩ ·) (Set.inter_eq_right.2 fun z hz ↦ hz.1)
  have h₂ : bundleGraph g₂ = G' ∩ (fun z ↦ z.1.1) ⁻¹' {x | x.2.2 ∈ U₁ ∩ U₂} := by
    rw [d₂, c₂, e₂, Set.inter_assoc]
    exact congrArg (G' ∩ ·) (Set.inter_eq_right.2 fun z hz ↦ hz.2)
  obtain rfl : N₁ = N₂ := Total.toInf_injective.image_injective (by
    rw [← image_bundleGraph g₁, ← image_bundleGraph g₂, h₁, h₂, Set.image_inter_preimage, h,
      Set.image_inter_preimage])
  obtain rfl : g₁ = g₂ := hN₁.existsUnique_isLift.unique
    ⟨hg₁, fun z hz ↦ hl z (h₁.subset hz).1⟩ ⟨hg₂, fun z hz ↦ hl' z (h₂.subset hz).1⟩
  exact (h₂.subset (h₁.superset ⟨hz, hs₁, hs₂⟩)).1

/-- The points and vectors under the graph of a pulled back family. -/
theorem mem_image_preimage {m : ℕ} (f : Fin (m + 1) → Fin (l + 1))
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) k l)) (x : TotalInf k m) :
    x ∈ (fun z ↦ z.1.1) '' (GraphInf.map f ⁻¹' G) ↔ TotalInf.map f x ∈ (fun z ↦ z.1.1) '' G :=
  ⟨fun ⟨z, hz, e⟩ ↦ ⟨_, hz, congrArg (TotalInf.map f) e⟩,
    fun ⟨w, hw, e⟩ ↦ ⟨((x, w.1.2), w.2), by
      rwa [Set.mem_preimage, GraphInf.map, ← e], rfl⟩⟩

/-- The space of the bundle maps to `θ*γ_d` from the tangent bundle of the submanifold `M` of
`ℝ^r × ℝ^k`: the structured families with the constant underlying family `M`. -/
def bundleMaps (θ : C(X, infiniteGrassmannian d)) (M : Set (Total r k 0)) :
    (families (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d k).Subcomplex where
  obj _ := {G | ∀ x, x ∈ (fun z ↦ z.1.1) '' G.1 ↔
    (x.1, x.2.1, ExtSimplex.vertex 0) ∈ Total.toInf '' M}
  map f G hG x := (mem_image_preimage f.unop.toOrderHom G.1 x).trans (hG _)

/-- The paths of planes are lifts of themselves. -/
def idLifting (d : ℕ) : PathLifting (.id (infiniteGrassmannian d)) where
  lift := ⟨fun p ↦ p.1.1.2 p.2, by fun_prop⟩
  lift_zero y := y.2
  comp_lift _ _ := rfl

/-- **The bundle maps to the universal bundle form a contractible space.**  The space of the bundle
maps from the tangent bundle of a submanifold to `γ_d` contracts to a point. -/
theorem exists_homotopy_const {M : Set (Total r k 0)} (hM : IsFamily d Set.univ M) :
    ∃ x₀ : (bundleMaps (.id (infiniteGrassmannian d)) M : SSet) _⦋0⦌,
      Nonempty (SSet.Homotopy (𝟙 _) (SSet.const x₀)) := by
  obtain ⟨f, ⟨hf, hl⟩, -⟩ := hM.existsUnique_isLift
  let x₀ : (bundleMaps (.id (infiniteGrassmannian d)) M : SSet) _⦋0⦌ :=
    ⟨⟨bundleGraph f, .of_isFamily hM hf rfl⟩, fun x ↦ by
      have e : ((x.1, x.2.1, ExtSimplex.vertex 0) : TotalInf k 0) = x :=
        Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))
      rw [image_bundleGraph]
      exact Iff.of_eq (congrArg (· ∈ Total.toInf '' M) e.symm)⟩
  let H (L : SimplexCategoryᵒᵖ) (u : C(ExtSimplex L.unop.len, I))
      (G : (bundleMaps (.id (infiniteGrassmannian d)) M).obj L) :
      (bundleMaps (.id (infiniteGrassmannian d)) M).obj L :=
    ⟨⟨deform (idLifting d) (fun _ ↦ 1) u G.1.1, isStructuredFamily_deform _ continuous_const
      u.continuous G.1.2 (.inl fun _ ↦ one_ne_zero)⟩, fun x ↦ by
        rw [image_deform continuous_const u.continuous G.1.2 (.inl fun _ ↦ one_ne_zero)]
        exact G.2 x⟩
  exact ⟨x₀, ⟨
    { h :=
        { app := fun L ↦ TypeCat.ofHom fun x ↦
            H L ⟨time (SSet.stdSimplex.objEquiv x.2).toOrderHom, continuous_time _⟩ x.1
          naturality := fun L L' f ↦ by
            ext x : 3
            refine Subtype.ext (Subtype.ext ?_)
            change deform _ (fun _ ↦ 1) (time ((SSet.stdSimplex.objEquiv x.2).toOrderHom ∘
              f.unop.toOrderHom)) (GraphInf.map f.unop.toOrderHom ⁻¹' x.1.1.1) =
                GraphInf.map f.unop.toOrderHom ⁻¹' deform _ (fun _ ↦ 1)
                  (time (SSet.stdSimplex.objEquiv x.2).toOrderHom) x.1.1.1
            rw [preimage_deform, funext (time_comp _ _)]
            rfl }
      h₀ := by
        ext L G : 4
        exact Subtype.ext (Subtype.ext ((congrArg (deform _ (fun _ ↦ 1) · G.1.1) time_zero).trans
          (deform_zero continuous_const G.1.2 (.inl fun _ ↦ one_ne_zero))))
      h₁ := by
        ext L G : 4
        let G₁ := H L ⟨fun _ ↦ 1, continuous_const⟩ G
        let G₂ := (SSet.const x₀ : (bundleMaps _ M : SSet) ⟶ _).app L G
        have e : (fun z ↦ z.1.1) '' G₁.1.1 = (fun z ↦ z.1.1) '' G₂.1.1 :=
          Set.ext fun x ↦ (G₁.2 x).trans (G₂.2 x).symm
        have l₁ : IsLift G₁.1.1 :=
          isLift_deform_one (Λ := idLifting d) (c := fun _ ↦ 1) (G := G.1.1)
        have l₂ : IsLift G₂.1.1 := fun z hz ↦ hl _ hz
        refine Subtype.ext (Subtype.ext ?_)
        refine (congrArg (deform _ (fun _ ↦ 1) · G.1.1) time_one).trans ?_
        exact (l₁.subset l₂ G₁.1.2 G₂.1.2 e).antisymm (l₂.subset l₁ G₂.1.2 G₁.1.2 e.symm)
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }⟩⟩

end StrictLifts

end CobordismProgram
