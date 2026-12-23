import Canon.AlgebraicTopology.Spectrum.IndexingSetEquivalence
import Canon.Lemmas.Spectrum.CofreeIndiscreteSpectrum

noncomputable section

namespace CoordinateFree.IndexingSetEquivalenceSanity

open CategoryTheory OnePoint Topology

universe u

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (A : IndexingSet U)

/-- A member of `A`, seen among all finite dimensional subspaces. -/
abbrev member (V : A) : (IndexingSet.univ : IndexingSet U) :=
  ⟨V.1, A.finiteDimensional_of_mem _ V.2⟩

/-- The functor keeps the spaces at members of `A`, their base points and structure maps. -/
theorem functor_obj (Z : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)) (V W : A)
    (h : V.1 ≤ W.1) (x : Z.obj.space (member A V)) (a : OnePoint ↥(W.1 ⊓ V.1ᗮ)) :
    ((Spectrum.restrictIndexingSetEquivalence A).functor.obj Z).obj.base V =
        Z.obj.base (member A V) ∧
      ((Spectrum.restrictIndexingSetEquivalence A).functor.obj Z).obj.structureMap V W h (x, a) =
        Z.obj.structureMap (member A V) (member A W) h (x, a) :=
  ⟨rfl, rfl⟩

/-- A value: on the cofree spectrum the restricted structure maps translate functions, `a` sending
`f` to `c ↦ f (a + c)`. -/
theorem functor_cofree_translate (V W : A) (h : V.1 ≤ W.1)
    (f : (Models.cofreeSpectrum (IndexingSet.univ : IndexingSet U)).obj.space (member A V))
    (a : ↥(W.1 ⊓ V.1ᗮ)) :
    ((Spectrum.restrictIndexingSetEquivalence A).functor.obj
      (Models.cofreeSpectrum IndexingSet.univ)).obj.structureMap V W h (f, OnePoint.some a) =
      fun c => f (Models.addPerp h (a, c)) :=
  rfl

/-- The functor keeps the components of maps. -/
theorem functor_map {Z Z' : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)} (f : Z ⟶ Z')
    (V : A) (x : Z.obj.space (member A V)) :
    ((Spectrum.restrictIndexingSetEquivalence A).functor.map f).hom.map V x =
      f.hom.map (member A V) x :=
  rfl

/-- At any finite dimensional `V`, the inverse has the loop space `Ω^{W − V} X W` for each `W` in
`A` containing `V`. -/
theorem inverse_obj_space (X : Spectrum.{u, u} A) (V : (IndexingSet.univ : IndexingSet U)) (W : A)
    (h : V.1 ≤ W.1) :
    Nonempty (((Spectrum.restrictIndexingSetEquivalence A).inverse.obj X).obj.space V ≃ₜ
      ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (X.obj.base W)) :=
  ⟨X.evalAt ⟨W, h⟩⟩

/-- The inverse restricts to the identity. -/
theorem restrict_inverse (X : Spectrum.{u, u} A) :
    Nonempty ((Spectrum.restrictIndexingSetEquivalence A).functor.obj
      ((Spectrum.restrictIndexingSetEquivalence A).inverse.obj X) ≅ X) :=
  ⟨(Spectrum.restrictIndexingSetEquivalence A).counitIso.app X⟩

/-- Maps of spectra over `U` that agree on `A` are equal. -/
theorem eq_of_agree {Z Z' : Spectrum.{u, u} (IndexingSet.univ : IndexingSet U)} (f g : Z ⟶ Z')
    (h : ∀ V : A, ∀ x, f.hom.map (member A V) x = g.hom.map (member A V) x) : f = g :=
  (Spectrum.restrictIndexingSetEquivalence A).functor.map_injective <| ObjectProperty.hom_ext _ <|
    Prespectrum.Hom.ext <| funext fun V => ContinuousMap.ext fun x => h V x

/-- The indexing set of the finite dimensional subspaces containing a fixed one. -/
def above (V₀ : Submodule ℝ U) [FiniteDimensional ℝ V₀] : IndexingSet U where
  carrier := {V | FiniteDimensional ℝ V ∧ V₀ ≤ V}
  finiteDimensional_of_mem _ h := h.1
  exists_le W _ := ⟨W ⊔ V₀, ⟨inferInstance, le_sup_right⟩, le_sup_left⟩

/-- On `ℝ^∞` the inverse of restriction to the subspaces above a line gives a non-trivial space at
`0`, which is not one of those subspaces. -/
theorem inverse_nontrivial_at_zero (L : Submodule ℝ Models.RealInfty) [FiniteDimensional ℝ L]
    (hL : L ≠ ⊥) :
    (⊥ : Submodule ℝ Models.RealInfty) ∉ (above L).carrier ∧
      Nontrivial (((Spectrum.restrictIndexingSetEquivalence (above L)).inverse.obj
        ((Spectrum.restrictIndexingSetEquivalence (above L)).functor.obj
          (Models.cofreeSpectrum IndexingSet.univ))).obj.space
          ⟨⊥, show FiniteDimensional ℝ (⊥ : Submodule ℝ Models.RealInfty) from inferInstance⟩) := by
  refine ⟨fun h => hL (le_bot_iff.1 h.2), ?_⟩
  let Z := Models.cofreeSpectrum (IndexingSet.univ : IndexingSet Models.RealInfty)
  let V : (IndexingSet.univ : IndexingSet Models.RealInfty) :=
    ⟨⊥, show FiniteDimensional ℝ (⊥ : Submodule ℝ Models.RealInfty) from inferInstance⟩
  let e := (Spectrum.restrictIndexingSetEquivalence (above L)).unitIso.app Z
  have hinj : Function.Injective (e.hom.hom.map V) :=
    Function.LeftInverse.injective (g := e.inv.hom.map V) fun x =>
      congrArg (fun q : Z ⟶ Z => q.hom.map V x) e.hom_inv_id
  exact ⟨⟨_, _, hinj.ne (Models.origin_ne_base _ V)⟩⟩

/-- `ℝⁿ ⊆ ℝ^∞`, the span of the first `n` basis vectors. -/
def euclidean (n : ℕ) : Submodule ℝ Models.RealInfty :=
  Submodule.span ℝ ((fun i : ℕ => (⟨lp.single 2 i (1 : ℝ), Submodule.subset_span ⟨i, rfl⟩⟩ :
    Models.RealInfty)) '' Set.Iio n)

theorem euclidean_mono : Monotone euclidean := fun _ _ h =>
  Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))

theorem iSup_euclidean : ⨆ n, euclidean n = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact le_iSup euclidean (i + 1) (Submodule.subset_span ⟨i, Nat.lt_succ_self i, rfl⟩)
  | zero => exact zero_mem _
  | add x y hx hy ihx ihy => exact add_mem ihx ihy
  | smul c x hx ih => exact Submodule.smul_mem _ c ih

/-- The indexing set `{ℝ⁰, ℝ¹, …}` of `ℝ^∞`. -/
def euclideanIndexingSet : IndexingSet Models.RealInfty where
  carrier := Set.range euclidean
  finiteDimensional_of_mem := by
    rintro _ ⟨n, rfl⟩
    exact FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio n).image _)
  exists_le W hW := by
    obtain ⟨t, rfl⟩ := (Submodule.fg_iff_finiteDimensional W).2 hW
    choose f hf using fun x : Models.RealInfty =>
      (Submodule.mem_iSup_of_directed _ euclidean_mono.directed_le).1
        (iSup_euclidean.symm ▸ Submodule.mem_top (x := x) : x ∈ ⨆ n, euclidean n)
    exact ⟨_, ⟨t.sup f, rfl⟩, Submodule.span_le.2 fun x hx =>
      euclidean_mono (Finset.le_sup hx) (hf x)⟩

/-- For `A = {ℝⁿ}` the inverse takes `V ⊆ ℝⁿ` to the loop space `Ω^{ℝⁿ − V} X(ℝⁿ)`. -/
theorem euclidean_inverse_space (X : Spectrum.{0, 0} euclideanIndexingSet)
    (V : (IndexingSet.univ : IndexingSet Models.RealInfty)) (n : ℕ) (h : V.1 ≤ euclidean n) :
    Nonempty (((Spectrum.restrictIndexingSetEquivalence euclideanIndexingSet).inverse.obj
        X).obj.space V ≃ₜ
      ContinuousMap.BasedMap (∞ : OnePoint ↥(euclidean n ⊓ V.1ᗮ))
        (X.obj.base ⟨euclidean n, n, rfl⟩)) :=
  inverse_obj_space euclideanIndexingSet X V ⟨euclidean n, n, rfl⟩ h

end CoordinateFree.IndexingSetEquivalenceSanity

end
