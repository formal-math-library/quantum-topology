import Canon.Lemmas.FactorizationHomology.Particles.Functor
import Canon.Lemmas.FactorizationHomology.SurfaceEmbedding

/-!
# Particles on disjoint unions

When the members that a morphism of families sends to a surface cover it, the configurations of
particles on the surface are the families of configurations on those members: a particle has a
connected body, so it lies on one of them.

## Main results

* `FactorizationHomology.ParticleKind.bijective_images`
-/

open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory InfinityCat Topology
open OperadicNerve.Fam

noncomputable section

namespace FactorizationHomology.ParticleKind

variable {s : Bool} (K : ParticleKind s) {X Y : Families s} {d : SimplexCategoryᵒᵖ}

/-- The members that a morphism of families sends to a surface cover it. -/
def Covers (F : X ⟶ Y) (j : Fin Y.1) : Prop :=
  ∀ y : Y.2 j, ∃ (i : Fin X.1) (f : X.2 i ⟶ Y.2 j),
    F.1 i = Sum.inr ⟨j, f⟩ ∧ y ∈ Set.range (Surface.Hom.toContinuousMap f)

/-- The image of each member is open and closed. -/
theorem Covers.isClopen_range {F : X ⟶ Y} {j : Fin Y.1} (hF : Covers F j) {i : Fin X.1}
    {f : X.2 i ⟶ Y.2 j} (hf : F.1 i = Sum.inr ⟨j, f⟩) :
    IsClopen (Set.range (Surface.Hom.toContinuousMap f)) := by
  refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_),
    (Surface.Hom.isOpenEmbedding f).isOpen_range⟩
  obtain ⟨i', f', hf', hy'⟩ := hF y
  refine Filter.mem_of_superset ((Surface.Hom.isOpenEmbedding f').isOpen_range.mem_nhds hy')
    (Disjoint.subset_compl_right (F.2.2 i' i j f' f ?_ hf' hf))
  rintro rfl
  obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hf.symm.trans hf'))).2
  exact hy hy'

variable {K} {F : X ⟶ Y} {G : (sHom X Y).obj d} {j : Fin Y.1}

/-- A simplex of particles comes from one of the members that cover the surface. -/
theorem Covers.exists_carriesSimplex (hF : Covers F j) (hG : ∀ p, simplexMap G p = F)
    (τ : K.Simplex (Y.2 j) d) : ∃ i σ, K.CarriesSimplex G i j σ τ := by
  let T := TopCat.toSSetObjEquiv _ d τ
  obtain ⟨i, f, hf, h₀⟩ := hF (K.centre _ (T (stdSimplex.vertex 0)))
  have hcl := hF.isClopen_range hf
  have : PreconnectedSpace (stdSimplex ℝ (Fin (d.unop.len + 1))) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ _).isPreconnected
  have hall := (hcl.preimage ((K.centre _).continuous.comp T.continuous)).eq_univ ⟨_, h₀⟩
  choose g hg using fun p => K.mem_range_act f ((K.isPreconnected_body (T p)).subset_isClopen hcl
    ⟨_, K.centre_mem _, Set.eq_univ_iff_forall.1 hall p⟩)
  have hc : Continuous g := (K.isEmbedding_act f).continuous_iff.2
    (T.continuous.congr fun p => (hg p).symm)
  refine ⟨i, (TopCat.toSSetObjEquiv _ d).symm ⟨g, hc⟩, fun p =>
    ⟨f, (congrArg (fun H => H.1 i) (hG p)).trans hf, ?_⟩⟩
  rw [Equiv.apply_symm_apply]
  exact hg p

/-- A simplex of particles comes from one member only. -/
theorem CarriesSimplex.member_unique {i i' : Fin X.1} {σ : K.Simplex (X.2 i) d}
    {σ' : K.Simplex (X.2 i') d} {τ : K.Simplex (Y.2 j) d} (h : K.CarriesSimplex G i j σ τ)
    (h' : K.CarriesSimplex G i' j σ' τ) : i = i' := by
  obtain ⟨f, hf, e⟩ := h (stdSimplex.vertex 0)
  obtain ⟨f', hf', e'⟩ := h' (stdSimplex.vertex 0)
  by_contra hne
  exact Set.disjoint_left.1 ((simplexMap G (stdSimplex.vertex 0)).2.2 i i' j f f' hne hf hf')
    ⟨_, (K.centre_act f _).symm.trans (congrArg (K.centre _) e)⟩
    ⟨_, (K.centre_act f' _).symm.trans (congrArg (K.centre _) e')⟩

/-- A simplex of particles comes from one simplex only. -/
theorem CarriesSimplex.source_unique {i : Fin X.1} {σ σ' : K.Simplex (X.2 i) d}
    {τ : K.Simplex (Y.2 j) d} (h : K.CarriesSimplex G i j σ τ)
    (h' : K.CarriesSimplex G i j σ' τ) : σ = σ' := by
  refine (TopCat.toSSetObjEquiv _ d).injective (ContinuousMap.ext fun p => ?_)
  obtain ⟨f, hf, e⟩ := h p
  obtain ⟨f', hf', e'⟩ := h' p
  obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hf.symm.trans hf'))).2
  exact (K.isEmbedding_act f).injective (e.trans e'.symm)

/-- The configurations of particles on a surface are the families of configurations on the members
that cover it. -/
theorem Covers.bijective_images (hF : Covers F j) (hG : ∀ p, simplexMap G p = F)
    {α : Fin X.1 → Option (Fin Y.1)} (hα : index G = α) :
    Function.Bijective (K.images G hα j) := by
  choose g hg using fun i : {i : Fin X.1 // α i = some j} =>
    K.exists_carriesSimplex G ((congrFun hα i.1).trans i.2)
  constructor
  · have key {x x' : ∀ i : {i : Fin X.1 // α i = some j}, (K.config (X.2 i.1)).obj d}
        (h : K.images G hα j x = K.images G hα j x') (i) : (x i).1 ⊆ (x' i).1 := fun σ hσ => by
      obtain ⟨i', σ', hσ', h'⟩ : g i σ ∈ (K.images G hα j x').1 := h ▸ ⟨i, σ, hσ, hg i σ⟩
      obtain rfl : i = i' := Subtype.ext ((hg i σ).member_unique h')
      exact (hg i σ).source_unique h' ▸ hσ'
    exact fun x x' h => funext fun i => Subtype.ext ((key h i).antisymm (key h.symm i))
  · intro y
    refine ⟨fun i => ⟨g i ⁻¹' y.1, y.2.1.preimage fun σ _ σ' _ e =>
      (hg i σ).source_unique (e ▸ hg i σ'), fun σ hσ σ' hσ' hne p => ?_⟩, ?_⟩
    · obtain ⟨f, hf, e⟩ := hg i σ p
      obtain ⟨f', hf', e'⟩ := hg i σ' p
      obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hf.symm.trans hf'))).2
      have h := y.2.2 hσ hσ' (fun e => hne ((hg i σ).source_unique (e ▸ hg i σ'))) p
      rw [← e, ← e', K.body_act, K.body_act] at h
      exact h.of_image
    · refine Subtype.ext (Set.ext fun τ => ⟨?_, fun hτ => ?_⟩)
      · rintro ⟨i, σ, hσ, h⟩
        exact (hg i σ).unique h ▸ hσ
      · obtain ⟨i, σ, h⟩ := hF.exists_carriesSimplex hG τ
        have hi : α i = some j := (congrFun hα i).symm.trans h.index_eq
        exact ⟨⟨i, hi⟩, σ, show g ⟨i, hi⟩ σ ∈ y.1 from (hg ⟨i, hi⟩ σ).unique h ▸ hτ, h⟩

end FactorizationHomology.ParticleKind

end
