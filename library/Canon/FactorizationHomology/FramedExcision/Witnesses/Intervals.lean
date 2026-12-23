/-
Disjoint unions of intervals among the manifolds of dimension one, which are not the manifolds with
a tangential structure.
-/
import Canon.FactorizationHomology.DiskOperad.Sanity
import Canon.FactorizationHomology.FramedExcision
import Canon.FactorizationHomology.Models.OpenDisks
import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.LowDimension
import Canon.Lemmas.InfinityCat.UniversalMapRestriction
import Canon.Models.TangleStacking.LevelCircleAnnulus

/-!
# Disjoint unions of intervals

The disjoint unions of open intervals are closed under embeddings of manifolds of dimension one and
under disjoint unions.  So they form a symmetric monoidal ∞-category with a right fibration to all
manifolds.  But this is no tangential structure: the open balls of the circle are intervals, and the
circle is not a union of intervals.

## Main results

* `ComplementaryLemmas.Intervals.isRightFibration_forget`
* `ComplementaryLemmas.Intervals.not_hasLocalFramings`
-/

open CategoryTheory SSet Simplicial Opposite Topology InfinityCat FactorizationHomology
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace ComplementaryLemmas.Intervals

/-- A manifold that embeds in a disjoint union of lines is a disjoint union of lines. -/
theorem exists_homeomorph_of_hom {N M : Mfld.{0} 1} (f : N ⟶ M)
    (hM : ∃ m : ℕ, Nonempty (M ≃ₜ Fin m × EuclideanSpace ℝ (Fin 1))) :
    ∃ m : ℕ, Nonempty (N ≃ₜ Fin m × EuclideanSpace ℝ (Fin 1)) := by
  obtain ⟨m, ⟨e⟩⟩ := hM
  have := N.2.finite_connectedComponents
  have hN := FurtherTheory.GluedManifold.isOpen_component_and_line_or_circle N.2.isManifold
  let C (c : ConnectedComponents N) : Set N := (↑) ⁻¹' {c}
  have hC (c) : ∃ k : ℕ, Nonempty (C c ≃ₜ Fin k × EuclideanSpace ℝ (Fin 1)) := by
    rcases (hN c).2 with ⟨⟨r⟩⟩ | ⟨⟨r⟩⟩
    · exact ⟨1, ⟨(nonempty_homeomorph_euclidean_one r).some.trans
        (Homeomorph.uniqueProd _ _).symm⟩⟩
    · -- a circle does not embed in a line
      let g : Circle → Fin m × EuclideanSpace ℝ (Fin 1) := fun z => e (f.1 (r.symm z))
      have hg : Continuous g := e.continuous.comp (f.1.continuous.comp
        (continuous_subtype_val.comp r.symm.continuous))
      obtain ⟨i⟩ := nonempty_homeomorph_euclidean_one
        (Homeomorph.refl ℝ)
      refine (TangleStacking.not_injective_circle_real
        (i.symm.continuous.comp (continuous_snd.comp hg)) fun z w h => r.symm.injective
          (Subtype.ext (f.2.injective (e.injective (Prod.ext ?_ (i.symm.injective h)))))).elim
      exact (IsLocallyConstant.iff_continuous _).2 (continuous_fst.comp hg)
        |>.apply_eq_of_preconnectedSpace z w
  obtain ⟨k, ⟨r⟩⟩ := exists_homeomorph_sigma_fin_prod hC
  have hs : IsOpenEmbedding fun x : Σ c, C c => (x.2 : N) :=
    isOpenEmbedding_sigma_of_pairwise_disjoint (fun c (x : C c) => (x : N))
      (fun c => (hN c).1.isOpenEmbedding_subtypeVal) fun c d h =>
        ((Set.disjoint_singleton.2 h).preimage _).mono Subtype.range_coe.le Subtype.range_coe.le
  exact ⟨k, ⟨(hs.isEmbedding.toHomeomorphOfSurjective fun x => ⟨⟨x, x, rfl⟩, rfl⟩).symm.trans r⟩⟩

/-- Over the disjoint unions of intervals lie disjoint unions of intervals. -/
theorem source_mem (ε : (underlying (MfldOp.proj.{0} 1) : SSet.{1}) _⦋1⦌)
    (h : (MfldOp.{0} 1).δ 0 ε.1 ∈ (DiskOp.{0} 1).obj (op ⦋0⦌)) :
    (MfldOp.{0} 1).δ 1 ε.1 ∈ (DiskOp.{0} 1).obj (op ⦋0⦌) := by
  obtain ⟨X, Y, f, hf⟩ : ∃ (X Y : MfldOp.Fam.{0} 1) (f : X ⟶ Y), ε.1 =
      (CoherentNerve.ofNerve (MfldOp.Fam.{0} 1)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ ε.1⟩
  have hi (i) : MfldOp.Fam.Hom.index f i ≠ none := by
    have h₁ : (MfldOp.proj.{0} 1).app _ ε.1 = (SSet.const (NFin.pt 1)).app (op ⦋1⦌) ε :=
      congrArg (fun φ => φ.app (op ⦋1⦌) ε) (fibre_ι_comp (MfldOp.proj.{0} 1) (NFin.pt 1))
    have h₂ : ∀ i : Fin (((SSet.const (NFin.pt 1)).app (op ⦋1⦌) ε :
        ComposableArrows FinPtd.{1} 1).obj 0).card, ((SSet.const (NFin.pt 1)).app (op ⦋1⦌) ε :
        ComposableArrows FinPtd.{1} 1).hom i ≠ none := fun i => Option.some_ne_none i
    rw [← h₁, hf, MfldOp.proj_app_edge] at h₂
    exact h₂ i
  rw [hf, MfldOp.δ_zero_ofNerve_app_mk₁] at h
  rw [hf, MfldOp.δ_one_ofNerve_app_mk₁]
  refine (mem_diskOp_vertex_iff _).2 fun i => ?_
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hi i)
  obtain ⟨g, -⟩ := MfldOp.Fam.exists_emb_of_index_eq_some f hj
  exact exists_homeomorph_of_hom g ((mem_diskOp_vertex_iff _).1 h j)

/-- The symmetric monoidal structure of the disjoint unions of intervals. -/
abbrev proj : (DiskOp.{0} 1 : SSet.{1}) ⟶ NFin.{1} :=
  (DiskOp.{0} 1).ι ≫ MfldOp.proj 1

/-- The disjoint unions of intervals among all manifolds of dimension one. -/
abbrev forget : (underlying proj : SSet.{1}) ⟶ underlying (MfldOp.proj.{0} 1) :=
  IsFramingTheory.forget 1 proj (DiskOp.{0} 1).ι rfl

instance mono_forget : Mono forget :=
  have : Mono (forget ≫ (underlying (MfldOp.proj.{0} 1)).ι) :=
    inferInstanceAs (Mono ((underlying proj).ι ≫ (DiskOp.{0} 1).ι))
  mono_of_mono forget (underlying (MfldOp.proj.{0} 1)).ι

/-- A diagram of manifolds that are disjoint unions of intervals is a diagram of those. -/
theorem exists_comp_forget_eq {K : SSet.{1}} (τ : K ⟶ underlying (MfldOp.proj.{0} 1))
    (h : ∀ v : K _⦋0⦌, (τ.app _ v).1 ∈ (DiskOp.{0} 1).obj (op ⦋0⦌)) :
    ∃ σ : K ⟶ underlying proj, σ ≫ forget = τ := by
  let σ : K ⟶ (DiskOp.{0} 1 : SSet.{1}) := Subcomplex.lift (τ ≫ (underlying _).ι)
    (range_le_fullSubcomplex _ fun v => (vertex_mem_fullSubcomplex_iff _).1 (h v))
  refine ⟨Subcomplex.lift σ (range_le_fibre _ _ _ ?_), ?_⟩
  · change (τ ≫ (underlying _).ι) ≫ MfldOp.proj 1 = _
    rw [Category.assoc, fibre_ι_comp, comp_const]
  · rw [← cancel_mono (underlying (MfldOp.proj.{0} 1)).ι]
    rfl

/-- An interval restricts to intervals: the disjoint unions of intervals are a right fibration. -/
theorem isRightFibration_forget : InfinityCat.IsRightFibration forget := by
  intro n i hi σ₀ τ h
  -- the last vertex lies in the horn, and there is an edge to it from each vertex
  have hlast : (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)) : (Δ[n + 1] : SSet.{1}) _⦋0⦌) ∈
      (Λ[n + 1, i]).obj (op ⦋0⦌) := by
    rw [mem_horn_iff]
    intro hc
    rcases hc.ge (Set.mem_univ 0) with ⟨_, h⟩ | h
    · exact absurd h (Fin.last_pos.ne')
    · exact absurd h hi.ne
  obtain ⟨σ, hσ⟩ := exists_comp_forget_eq τ fun v => by
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    let e : (Δ[n + 1] : SSet.{1}) _⦋1⦌ := stdSimplex.edge (n + 1) j (Fin.last _) (Fin.le_last j)
    have h₀ : (Δ[n + 1] : SSet.{1}).δ 0 e = stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)) :=
      stdSimplex.obj₀Equiv.injective rfl
    have h₁ : (Δ[n + 1] : SSet.{1}).δ 1 e = stdSimplex.obj₀Equiv.symm j :=
      stdSimplex.obj₀Equiv.injective rfl
    rw [← h₁, SSet.δ_naturality_apply]
    refine source_mem _ ?_
    have h' : (MfldOp.{0} 1).δ 0 (τ.app _ e).1 = (σ₀.app _ ⟨_, hlast⟩).1.1 :=
      (congrArg Subtype.val ((SSet.δ_naturality_apply τ 0 e).symm.trans
        (congrArg (τ.app _) h₀))).trans
          (congrArg (fun φ => (φ.app (op ⦋0⦌) ⟨_, hlast⟩).1) h).symm
    exact h' ▸ (σ₀.app _ ⟨_, hlast⟩).1.2
  refine ⟨σ, ?_, hσ⟩
  rw [← cancel_mono forget, Category.assoc, hσ, h]

/-- **The property of being a disjoint union of intervals is not local.** -/
theorem not_hasLocalFramings : ¬ HasLocalFramings 1 proj (DiskOp.{0} 1).ι rfl := by
  intro h
  let M : Mfld.{0} 1 := ⟨TopCat.of (AddCircle (1 : ℝ)), isFinitaryManifold_addCircle⟩
  obtain ⟨f, hf⟩ := exists_comp_forget_eq (nerveMap (openBalls 1 M).ι ≫ embeddedManifolds 1 M)
    fun v => by
      obtain ⟨U, rfl⟩ := nerveEquiv.symm.surjective v
      obtain ⟨e⟩ := U.property
      exact pt_mem_diskOp (m := 1) (M := U.obj.left) (e.trans (Homeomorph.uniqueProd _ _).symm)
  obtain ⟨-, -, g, -⟩ := (isLocalAlong_iff_isEquivalence_precomp _ _).1 (h M)
  let m := g.app (op ⦋0⦌) ⟨fst _ _ ≫ f, by rw [Category.assoc]; exact congrArg _ hf⟩
  let x : (underlying proj : SSet.{1}) _⦋0⦌ :=
    m.1.app (op ⦋0⦌) (nerveEquiv.symm (Over.mk (𝟙 M)), stdSimplex.obj₀Equiv.symm 0)
  have hx : x.1.1 = MfldOp.pt M :=
    (congrArg (fun φ => (φ.app (op ⦋0⦌)
      (nerveEquiv.symm (Over.mk (𝟙 M)), stdSimplex.obj₀Equiv.symm 0)).1) m.2).trans
        (congrArg ((MfldOp.ofNerve 1).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  exact pt_addCircle_not_mem_diskOp (hx ▸ x.1.2)

end ComplementaryLemmas.Intervals
