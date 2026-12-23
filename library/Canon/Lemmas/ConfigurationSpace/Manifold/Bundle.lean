import Canon.Lemmas.ConfigurationSpace.Manifold.Motion
import Canon.Lemmas.ConfigurationSpace.Manifold.Transport
import Canon.Lemmas.Topology.UnorderedConfiguration
import Canon.Topology.FiberBundle.Classical

/-!
# Forgetting some points of a configuration on a manifold

For a connected Hausdorff manifold without boundary of dimension at least two, forgetting some of
the points of an ordered configuration is a fibre bundle, whose fibre consists of the
configurations of the forgotten points in the complement of any tuple of the others
(Fadell–Neuwirth).

## Main results

* `ConfigurationSpace.isFiberBundle_of_motions`: the bundle, from local families of
  homeomorphisms that carry one tuple to all tuples nearby.
* `ConfigurationSpace.isFiberBundle_forget`: the case of a manifold.
* `ConfigurationSpace.isFiberBundle_point`: remembering one point.
-/

open Set Function Topology

noncomputable section

namespace Bundle

variable {B B' Z F : Type*} [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace Z]
  [TopologicalSpace F] {p : Z → B}

/-- A homeomorphism of the part over an open set with a product, over that set, is a
trivialisation. -/
theorem exists_trivialization_of_homeomorph [Nonempty F] {U : Set B} (hU : IsOpen U)
    (h : ↥(p ⁻¹' U) ≃ₜ U × F) (hh : ∀ z, (h z).1.1 = p z.1) (hp : Continuous p) {b : B}
    (hb : b ∈ U) : ∃ e : Trivialization F p, e.baseSet = U := by
  classical
  obtain ⟨f₀⟩ := ‹Nonempty F›
  let g : B × F → Z := fun _ => (h.symm (⟨b, hb⟩, f₀)).1
  let inv : B × F → Z := fun x => if hx : x.1 ∈ U then (h.symm (⟨x.1, hx⟩, x.2)).1 else g x
  let fwd : Z → B × F := fun z => (p z, if hz : p z ∈ U then (h ⟨z, hz⟩).2 else f₀)
  refine ⟨{
    toFun := fwd
    invFun := inv
    source := p ⁻¹' U
    target := U ×ˢ univ
    map_source' := fun z hz => ⟨hz, mem_univ _⟩
    map_target' := fun x hx => ?_
    left_inv' := fun z hz => ?_
    right_inv' := fun x hx => ?_
    open_source := hU.preimage hp
    open_target := hU.prod isOpen_univ
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_
    baseSet := U
    open_baseSet := hU
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun _ _ => rfl }, rfl⟩
  · simp only [inv, dif_pos hx.1]
    exact (h.symm _).2
  · show inv (p z, _) = z
    rw [dif_pos (show p z ∈ U from hz)]
    simp only [inv, dif_pos (show p z ∈ U from hz)]
    rw [show ((⟨p z, hz⟩ : U), (h ⟨z, hz⟩).2) = h ⟨z, hz⟩ from
      Prod.ext (Subtype.ext (hh ⟨z, hz⟩).symm) rfl, h.symm_apply_apply]
  · obtain ⟨x₁, x₂⟩ := x
    simp only [inv, dif_pos hx.1]
    have e : p (h.symm (⟨x₁, hx.1⟩, x₂)).1 = x₁ := by rw [← hh, h.apply_symm_apply]
    refine Prod.ext e ?_
    show (if hz : p (h.symm (⟨x₁, hx.1⟩, x₂)).1 ∈ U then _ else f₀) = x₂
    rw [dif_pos (show p (h.symm (⟨x₁, hx.1⟩, x₂)).1 ∈ U from (h.symm _).2)]
    show (h ⟨(h.symm _).1, _⟩).2 = x₂
    rw [Subtype.coe_eta, h.apply_symm_apply]
  · refine hp.continuousOn.prodMk (continuousOn_iff_continuous_domRestrict.2 ?_)
    refine (continuous_snd.comp h.continuous).congr fun z => ?_
    simp only [comp_apply, Set.domRestrict_apply, dif_pos (show p z.1 ∈ U from z.2)]
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    refine Continuous.congr (f := fun x : ↥(U ×ˢ (univ : Set F)) =>
      (h.symm (⟨x.1.1, x.2.1⟩, x.1.2)).1) ?_ fun x => ?_
    swap
    · simp only [Set.domRestrict_apply, inv, dif_pos (show x.1.1 ∈ U from x.2.1)]
    exact continuous_subtype_val.comp (h.symm.continuous.comp (by fun_prop))

/-- A fibre bundle followed by a homeomorphism of the base is a fibre bundle. -/
theorem IsFiberBundle.comp_homeomorph (hp : IsFiberBundle F p) (g : B ≃ₜ B') :
    IsFiberBundle F (g ∘ p) := fun b => by
  obtain ⟨e, he⟩ := hp (g.symm b)
  exact ⟨{
    toOpenPartialHomeomorph :=
      e.toOpenPartialHomeomorph.transHomeomorph (g.prodCongr (Homeomorph.refl F))
    baseSet := g.symm ⁻¹' e.baseSet
    open_baseSet := e.open_baseSet.preimage g.symm.continuous
    source_eq := by ext z; simp [e.source_eq]
    target_eq := by ext x; simp [e.target_eq]
    proj_toFun := fun z hz => congrArg g (e.proj_toFun z hz) }, he⟩

/-- The fibre of a fibre bundle can be replaced by a homeomorphic space. -/
theorem IsFiberBundle.congr_fiber {F' : Type*} [TopologicalSpace F'] (hp : IsFiberBundle F p)
    (h : F ≃ₜ F') : IsFiberBundle F' p := fun b => by
  obtain ⟨e, he⟩ := hp b
  exact ⟨e.transFiberHomeomorph h, he⟩

end Bundle

namespace ConfigurationSpace

open Bundle UnorderedConfigurationSpace

variable {ι κ μ : Type*} {Y : Type*} [TopologicalSpace Y]

/-- **The bundle from motions.** If near each tuple `b` a family of homeomorphisms carries `a₀`
to all tuples nearby, forgetting the points labelled by `μ` is a fibre bundle with fibre the
configurations of these points off `a₀`. -/
theorem isFiberBundle_of_motions (e : κ ⊕ μ ≃ ι)
    {p : TopCat.configurationSpace ι Y → TopCat.configurationSpace κ Y}
    (hp : ∀ w i, (p w).1 i = w.1 (e (Sum.inl i))) (a₀ : TopCat.configurationSpace κ Y)
    [Nonempty (TopCat.configurationSpace μ ↥(range a₀.1)ᶜ)]
    (H : ∀ b : TopCat.configurationSpace κ Y, ∃ U : Set (TopCat.configurationSpace κ Y),
      IsOpen U ∧ b ∈ U ∧ ∃ Φ : U × Y ≃ₜ U × Y,
        (∀ x, (Φ x).1 = x.1) ∧ ∀ u i, (Φ (u, a₀.1 i)).2 = u.1.1 i) :
    IsFiberBundle (TopCat.configurationSpace μ ↥(range a₀.1)ᶜ) p := fun b => by
  have hpc : Continuous p := continuous_tuple fun i => by
    simpa only [hp] using continuous_entry (e (Sum.inl i))
  obtain ⟨U, hU, hbU, Φ, hΦ, hΦa⟩ := H b
  have hs : ∀ x, (Φ.symm x).1 = x.1 := fun x => by
    rw [← hΦ (Φ.symm x), Φ.apply_symm_apply]
  have hΦs : ∀ u y, (Φ (u, (Φ.symm (u, y)).2)).2 = y := fun u y => by
    rw [show ((u, (Φ.symm (u, y)).2) : U × Y) = Φ.symm (u, y) from
      Prod.ext (hs (u, y)).symm rfl, Φ.apply_symm_apply]
  have hsΦ : ∀ u y, (Φ.symm (u, (Φ (u, y)).2)).2 = y := fun u y => by
    rw [show ((u, (Φ (u, y)).2) : U × Y) = Φ (u, y) from Prod.ext (hΦ (u, y)).symm rfl,
      Φ.symm_apply_apply]
  have hoff : ∀ (z : ↥(p ⁻¹' U)) j,
      (Φ.symm (⟨p z.1, z.2⟩, z.1.1 (e (Sum.inr j)))).2 ∈ (range a₀.1)ᶜ := fun z j ⟨i, hi⟩ => by
    have h := congrArg (fun y => (Φ ((⟨p z.1, z.2⟩ : U), y)).2) hi
    simp only [hΦa, hp, hΦs] at h
    exact Sum.inl_ne_inr (e.injective (z.1.2 h))
  let back : U × TopCat.configurationSpace μ ↥(range a₀.1)ᶜ → ι → Y := fun x k =>
    Sum.elim (fun i => x.1.1.1 i) (fun j => (Φ (x.1, (x.2.1 j).1)).2) (e.symm k)
  have hback : ∀ x, Injective (back x) := fun x => by
    have hΦinj : ∀ y y', (Φ (x.1, y)).2 = (Φ (x.1, y')).2 → y = y' := fun y y' h =>
      by rw [← hsΦ x.1 y, h, hsΦ]
    refine Injective.comp (Sum.elim_injective.2 ⟨x.1.1.2,
      fun j j' h => x.2.2 (Subtype.ext (hΦinj _ _ h)), fun i j h => ?_⟩) e.symm.injective
    rw [← hΦa x.1 i] at h
    exact (x.2.1 j).2 ⟨i, hΦinj _ _ h⟩
  let tup : U × TopCat.configurationSpace μ ↥(range a₀.1)ᶜ → TopCat.configurationSpace ι Y :=
    fun x => ⟨back x, hback x⟩
  have hbp : ∀ x, p (tup x) = x.1.1 := fun x => Subtype.ext (funext fun i =>
    (hp (tup x) i).trans (by simp [back, tup]))
  let h : ↥(p ⁻¹' U) ≃ₜ U × TopCat.configurationSpace μ ↥(range a₀.1)ᶜ := {
    toFun := fun z => (⟨p z.1, z.2⟩,
      ⟨fun j => ⟨(Φ.symm (⟨p z.1, z.2⟩, z.1.1 (e (Sum.inr j)))).2, hoff z j⟩, fun j j' hjj => by
        have := congrArg (fun y => (Φ ((⟨p z.1, z.2⟩ : U), y.1)).2) hjj
        simp only [hΦs] at this
        exact Sum.inr_injective (e.injective (z.1.2 this))⟩)
    invFun := fun x => ⟨tup x, show p _ ∈ U by rw [hbp]; exact x.1.2⟩
    left_inv := fun z => Subtype.ext (Subtype.ext (funext fun k => by
      obtain ⟨k, rfl⟩ := e.surjective k
      show back _ (e k) = _
      simp only [back, e.symm_apply_apply]
      cases k with
      | inl i => exact hp _ i
      | inr j => exact hΦs _ _))
    right_inv := fun x => by
      obtain ⟨u, f⟩ := x
      have hu : (⟨p (tup (u, f)), by rw [hbp]; exact u.2⟩ : U) = u :=
        Subtype.ext (hbp _)
      refine Prod.ext hu (Subtype.ext (funext fun j => Subtype.ext ?_))
      show (Φ.symm (_, back (u, f) (e (Sum.inr j)))).2 = _
      rw [hu]
      simp only [back, e.symm_apply_apply, Sum.elim_inr]
      exact hsΦ u _
    continuous_toFun := by
      refine ((hpc.comp continuous_subtype_val).subtype_mk _).prodMk (continuous_tuple fun j => ?_)
      refine Continuous.subtype_mk (continuous_snd.comp (Φ.symm.continuous.comp ?_)) _
      exact ((hpc.comp continuous_subtype_val).subtype_mk _).prodMk
        ((continuous_entry _).comp continuous_subtype_val)
    continuous_invFun := by
      refine Continuous.subtype_mk (continuous_tuple fun k => ?_) _
      show Continuous fun x => back x k
      cases hk : e.symm k with
      | inl i =>
        simp only [back, hk, Sum.elim_inl]
        exact (continuous_entry i).comp (continuous_subtype_val.comp continuous_fst)
      | inr j =>
        simp only [back, hk, Sum.elim_inr]
        exact continuous_snd.comp (Φ.continuous.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp ((continuous_entry j).comp continuous_snd)))) }
  obtain ⟨T, hT⟩ := exists_trivialization_of_homeomorph hU h (fun _ => rfl) hpc hbU
  exact ⟨T, hT ▸ hbU⟩

/-- A homeomorphism of spaces induces one of their configuration spaces. -/
def tupleHomeomorph {Y' : Type*} [TopologicalSpace Y'] (g : Y ≃ₜ Y') :
    TopCat.configurationSpace μ Y ≃ₜ TopCat.configurationSpace μ Y' where
  toFun w := ⟨g ∘ w.1, g.injective.comp w.2⟩
  invFun w := ⟨g.symm ∘ w.1, g.symm.injective.comp w.2⟩
  left_inv _ := Subtype.ext (funext fun _ => g.symm_apply_apply _)
  right_inv _ := Subtype.ext (funext fun _ => g.apply_symm_apply _)
  continuous_toFun := continuous_tuple fun i => g.continuous.comp (continuous_entry i)
  continuous_invFun := continuous_tuple fun i => g.symm.continuous.comp (continuous_entry i)

/-- An infinite space has configurations of any finite size off a finite set. -/
theorem nonempty_configurationSpace_compl [Infinite Y] [Finite μ] {A : Set Y} (hA : A.Finite) :
    Nonempty (TopCat.configurationSpace μ ↥Aᶜ) := by
  have : Infinite ↥Aᶜ := hA.infinite_compl.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin μ
  let f : μ ↪ ↥Aᶜ := (e.toEmbedding.trans Fin.valEmbedding).trans (Infinite.natEmbedding _)
  exact ⟨⟨f, f.injective⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [T2Space Y] [ChartedSpace E Y] [PreconnectedSpace Y]

omit [FiniteDimensional ℝ E] [T2Space Y] [PreconnectedSpace Y] in
include E in
/-- A nonempty manifold of positive dimension is infinite. -/
theorem infinite_of_chartedSpace [Nontrivial E] [Nonempty Y] : Infinite Y := by
  obtain ⟨x⟩ := ‹Nonempty Y›
  by_contra hY
  have : Finite Y := not_infinite_iff_finite.1 hY
  have : (𝓝[≠] (chartAt E x x)).NeBot := Module.punctured_nhds_neBot ℝ E _
  exact infinite_of_mem_nhds (chartAt E x x)
    ((chartAt E x).open_target.mem_nhds ((chartAt E x).map_source (mem_chart_source E x)))
    ((Set.toFinite ((chartAt E x).source)).image _ |>.subset (chartAt E x).image_source_eq_target.ge)

include E in
/-- **Fadell–Neuwirth.** On a connected manifold without boundary of dimension at least two,
forgetting some of the points is a fibre bundle, for every tuple of the others. -/
theorem isFiberBundle_forget (hE : 1 < Module.finrank ℝ E) [Finite κ] [Finite μ] [Nonempty Y]
    (e : κ ⊕ μ ≃ ι)
    {p : TopCat.configurationSpace ι Y → TopCat.configurationSpace κ Y}
    (hp : ∀ w i, (p w).1 i = w.1 (e (Sum.inl i))) (a₀ : TopCat.configurationSpace κ Y) :
    IsFiberBundle (TopCat.configurationSpace μ ↥(range a₀.1)ᶜ) p := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (zero_lt_one.trans hE)
  have := infinite_of_chartedSpace (E := E) (Y := Y)
  have := nonempty_configurationSpace_compl (μ := μ) (finite_range a₀.1)
  refine isFiberBundle_of_motions e hp a₀ fun b => ?_
  obtain ⟨g, hg⟩ := exists_homeomorph_forall_apply_eq hE a₀.2 b.2
  obtain ⟨U, hU, hbU, Φ, hΦ, hΦb⟩ := exists_motionFamily E b.2
  obtain ⟨Ψ, hΨ, hΨf⟩ := exists_comp_family Φ hΦ
    (f := fun u : ↥({w : TopCat.configurationSpace κ Y | w.1 ∈ U}) =>
      (⟨u.1.1, u.2⟩ : U))
    ((continuous_induced_dom.comp continuous_subtype_val).subtype_mk _)
  refine ⟨{w : TopCat.configurationSpace κ Y | w.1 ∈ U}, hU.preimage continuous_induced_dom, hbU,
    ((Homeomorph.refl _).prodCongr g).trans Ψ, fun x => hΨ _, fun u i => ?_⟩
  show (Ψ (u, g (a₀.1 i))).2 = _
  rw [hΨf, hg, hΦb]

include E in
/-- Remembering one point is a fibre bundle, for every position of that point. -/
theorem isFiberBundle_point (hE : 1 < Module.finrank ℝ E) [Finite μ] [Nonempty Y]
    (e : PUnit.{1} ⊕ μ ≃ ι) (a : Y) :
    IsFiberBundle (TopCat.configurationSpace μ ↥({a} : Set Y)ᶜ)
      (fun w : TopCat.configurationSpace ι Y => w.1 (e (Sum.inl PUnit.unit))) := by
  let g : TopCat.configurationSpace PUnit.{1} Y ≃ₜ Y := {
    toFun := fun w => w.1 PUnit.unit
    invFun := fun y => ⟨fun _ => y, fun _ _ _ => rfl⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := continuous_entry _
    continuous_invFun := continuous_tuple fun _ => continuous_id }
  let p : TopCat.configurationSpace ι Y → TopCat.configurationSpace PUnit.{1} Y :=
    fun w => ⟨fun i => w.1 (e (Sum.inl i)), fun _ _ _ => rfl⟩
  have hr : range (g.symm a).1 = {a} := range_const
  exact (((isFiberBundle_forget hE e (p := p) (fun _ _ => rfl) (g.symm a)).comp_homeomorph
    g).congr_fiber (tupleHomeomorph (Homeomorph.setCongr (congrArg compl hr))))

end ConfigurationSpace
