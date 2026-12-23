import Canon.Lemmas.Manifold.SmoothCompactOpen
import Canon.FactorizationHomology.SurfaceOperad
import Canon.Lemmas.InfinityCat.OperadicNerveUnion

/-!
# The empty oriented manifold and disjoint unions of oriented manifolds

* `OrientedMfld.exists_isBinaryDisjointUnion`: two oriented manifolds have a disjoint union in
  the topological category of oriented manifolds.
* `OrientedMfld.exists_empty`: the empty manifold has exactly one embedding in every manifold.
* `OrientedMfld.exists_sum_of_isDiscUnion`: a disjoint union of two disjoint unions of discs is
  a disjoint union of discs.
-/

open CategoryTheory Set Topology Manifold MonoidalCategory
open scoped ContDiff

noncomputable section

namespace SmoothMfld

variable {n : ℕ}

theorem isLocalDiffeomorph_sumElim {M N Z : SmoothMfld n} (f : M ⟶ Z) (g : N ⟶ Z) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (Sum.elim f.1 g.1 : (M.sum N).carrier → Z.carrier) := by
  have hs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (Sum.elim f.1 g.1 : (M.sum N).carrier → Z.carrier) :=
    f.2.2.contMDiff.sumElim g.2.2.contMDiff
  rintro (x | x)
  · obtain ⟨Φ, hx, hΦ⟩ := f.2.2 x
    exact ⟨{ toFun := Sum.elim f.1 g.1
             invFun := Sum.inl ∘ Φ.invFun
             source := Sum.inl '' Φ.source
             target := Φ.target
             map_source' := by
               rintro _ ⟨y, hy, rfl⟩
               change f.1 y ∈ Φ.target
               rw [hΦ hy]; exact Φ.map_source' hy
             map_target' := fun y hy => ⟨_, Φ.map_target' hy, rfl⟩
             left_inv' := by
               rintro _ ⟨y, hy, rfl⟩
               exact congrArg Sum.inl ((congrArg Φ.invFun (hΦ hy)).trans (Φ.left_inv' hy))
             right_inv' := fun y hy => (hΦ (Φ.map_target' hy)).trans (Φ.right_inv' hy)
             open_source := isOpenMap_inl _ Φ.open_source
             open_target := Φ.open_target
             contMDiffOn_toFun := hs.contMDiffOn
             contMDiffOn_invFun := ContMDiff.inl.comp_contMDiffOn Φ.contMDiffOn_invFun },
      ⟨x, hx, rfl⟩, fun _ _ => rfl⟩
  · obtain ⟨Φ, hx, hΦ⟩ := g.2.2 x
    exact ⟨{ toFun := Sum.elim f.1 g.1
             invFun := Sum.inr ∘ Φ.invFun
             source := Sum.inr '' Φ.source
             target := Φ.target
             map_source' := by
               rintro _ ⟨y, hy, rfl⟩
               change g.1 y ∈ Φ.target
               rw [hΦ hy]; exact Φ.map_source' hy
             map_target' := fun y hy => ⟨_, Φ.map_target' hy, rfl⟩
             left_inv' := by
               rintro _ ⟨y, hy, rfl⟩
               exact congrArg Sum.inr ((congrArg Φ.invFun (hΦ hy)).trans (Φ.left_inv' hy))
             right_inv' := fun y hy => (hΦ (Φ.map_target' hy)).trans (Φ.right_inv' hy)
             open_source := isOpenMap_inr _ Φ.open_source
             open_target := Φ.open_target
             contMDiffOn_toFun := hs.contMDiffOn
             contMDiffOn_invFun := ContMDiff.inr.comp_contMDiffOn Φ.contMDiffOn_invFun },
      ⟨x, hx, rfl⟩, fun _ _ => rfl⟩

end SmoothMfld

namespace OrientedMfld

open SmoothMfld

variable {n : ℕ}

theorem injective_points_map {M N : OrientedMfld n} (f : M ⟶ N) :
    Function.Injective ((points n).map f) :=
  f.1.2.1.injective

/-- The inclusion of the first summand of a disjoint union. -/
def inl (M N : OrientedMfld n) : M ⟶ M ⊗ N :=
  ⟨homMk Sum.inl IsOpenEmbedding.inl fun x =>
    ⟨inlPartialDiffeomorph M.toSmoothMfld N.toSmoothMfld x, Set.mem_univ x, fun _ _ => rfl⟩,
    fun x => (mul_one _).symm.trans
      (congrArg _ (jacobianSign_inl M.toSmoothMfld N.toSmoothMfld x).symm)⟩

/-- The inclusion of the second summand of a disjoint union. -/
def inr (M N : OrientedMfld n) : N ⟶ M ⊗ N :=
  ⟨homMk Sum.inr IsOpenEmbedding.inr fun x =>
    ⟨inrPartialDiffeomorph M.toSmoothMfld N.toSmoothMfld x, Set.mem_univ x, fun _ _ => rfl⟩,
    fun x => (mul_one _).symm.trans
      (congrArg _ (jacobianSign_inr M.toSmoothMfld N.toSmoothMfld x).symm)⟩

theorem exists_desc {M N Z : OrientedMfld n} (f : M ⟶ Z) (g : N ⟶ Z)
    (h : Disjoint (range f.1) (range g.1)) :
    ∃ k : M ⊗ N ⟶ Z, inl M N ≫ k = f ∧ inr M N ≫ k = g := by
  have hne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hd : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (Sum.elim f.1 g.1 : (M.toSmoothMfld.sum N.toSmoothMfld).carrier → Z.carrier) :=
    isLocalDiffeomorph_sumElim f.1 g.1
  have he : IsOpenEmbedding
      (Sum.elim f.1 g.1 : (M.toSmoothMfld.sum N.toSmoothMfld).carrier → Z.carrier) :=
    .of_continuous_injective_isOpenMap hd.contMDiff.continuous
      (Function.Injective.sumElim f.1.2.1.injective g.1.2.1.injective fun a b hab =>
        disjoint_left.1 h ⟨a, rfl⟩ ⟨b, hab.symm⟩) hd.isOpenMap
  refine ⟨⟨homMk _ he hd, ?_⟩, rfl, rfl⟩
  rintro (x | x)
  · have hJ : jacobianSign (M := M.toSmoothMfld) f.1 x =
        jacobianSign (M := M.toSmoothMfld.sum N.toSmoothMfld) (Sum.elim f.1 g.1) (Sum.inl x) := by
      refine Eq.trans (b := jacobianSign (M := M.toSmoothMfld)
        (Sum.elim f.1 g.1 ∘ Sum.inl) x) rfl ?_
      unfold jacobianSign
      erw [mfderiv_comp x (hd.contMDiff.mdifferentiableAt hne)
        (ContMDiff.mdifferentiableAt ContMDiff.inl hne),
        mfderiv_sumInl (p := Sum.inl x), ContinuousLinearMap.comp_id]; rfl
    exact (f.2 x).trans (congrArg _ hJ)
  · have hJ : jacobianSign (M := M.toSmoothMfld.sum N.toSmoothMfld) (Sum.elim f.1 g.1) (Sum.inr x) =
        jacobianSign (M := N.toSmoothMfld) g.1 x := by
      refine Eq.symm (Eq.trans (b := jacobianSign (M := N.toSmoothMfld)
        (Sum.elim f.1 g.1 ∘ Sum.inr) x) rfl ?_)
      unfold jacobianSign
      erw [mfderiv_comp x (hd.contMDiff.mdifferentiableAt hne)
        (ContMDiff.mdifferentiableAt ContMDiff.inr hne),
        mfderiv_sumInr, ContinuousLinearMap.comp_id]; rfl
    exact (g.2 x).trans (congrArg _ hJ.symm)

/-- An open subbasic set of embeddings out of a disjoint union, given by a chart of the first or
the second summand, comes from an open set of embeddings out of that summand. -/
theorem exists_isOpen_preimage_inl_inr (M N Z : OrientedMfld n) {S : Set (M ⊗ N ⟶ Z)}
    (f : (M ⊗ N).carrier → Z.carrier) (e : OpenPartialHomeomorph (M ⊗ N).carrier (EuclideanSpace ℝ (Fin n)))
    (e' : OpenPartialHomeomorph Z.carrier (EuclideanSpace ℝ (Fin n))) (K : Set (M ⊗ N).carrier) (r : ℕ) (ε : ℝ)
    (hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ f) (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) (M ⊗ N).carrier)
    (he' : e' ∈ atlas (EuclideanSpace ℝ (Fin n)) Z.carrier) (hK : IsCompact K) (hKe : K ⊆ e.source)
    (hfK : Set.MapsTo f K e'.source) (hε : 0 < ε)
    (hS : S = {g | Set.MapsTo g.1 K e'.source ∧ ∀ x ∈ K, ∀ k ≤ r,
      ‖iteratedFDeriv ℝ k (e' ∘ g.1 ∘ e.symm) (e x) -
        iteratedFDeriv ℝ k (e' ∘ f ∘ e.symm) (e x)‖ < ε}) :
    (∃ W : Set (M ⟶ Z), IsOpen W ∧ S = (inl M N ≫ ·) ⁻¹' W) ∨
      ∃ W : Set (N ⟶ Z), IsOpen W ∧ S = (inr M N ≫ ·) ⁻¹' W := by
  rcases ChartedSpace.mem_atlas_sum (M := M.carrier) (M' := N.carrier) he with
    ⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩
  · have hsrc : K ⊆ range Sum.inl := hKe.trans (by
      rw [OpenPartialHomeomorph.lift_openEmbedding_source]; exact image_subset_range _ _)
    refine Or.inl ⟨(fun g : M ⟶ Z => ⇑g.1) ⁻¹' {g | Set.MapsTo g (Sum.inl ⁻¹' K) e'.source ∧
      ∀ x ∈ (Sum.inl ⁻¹' K : Set M.carrier), ∀ k ≤ r,
        ‖iteratedFDeriv ℝ k (e' ∘ g ∘ e₀.symm) (e₀ x) -
          iteratedFDeriv ℝ k (e' ∘ (f ∘ Sum.inl) ∘ e₀.symm) (e₀ x)‖ < ε}, ?_, ?_⟩
    · refine (@isOpen_induced_iff _ _
        (smoothCompactOpen M.toSmoothMfld Z.toSmoothMfld) _ _).2 ⟨_, TopologicalSpace.isOpen_generateFrom_of_mem
        ⟨f ∘ Sum.inl, e₀, e', Sum.inl ⁻¹' K, r, ε, hf.comp ContMDiff.inl, he₀, he',
          IsOpenEmbedding.inl.isEmbedding.isInducing.isCompact_preimage' hK hsrc, fun x hx => ?_,
          fun x hx => hfK hx, hε, rfl⟩, rfl⟩
      have := hKe hx
      rw [OpenPartialHomeomorph.lift_openEmbedding_source] at this
      exact (Sum.inl_injective.mem_set_image).1 this
    · have hap : ∀ x : M.carrier, e₀.lift_openEmbedding (IsOpenEmbedding.inl (Y := N.carrier))
          (Sum.inl x) = e₀ x := fun x => OpenPartialHomeomorph.lift_openEmbedding_apply _ _
      rw [hS]; ext g
      change (_ ∧ _) ↔ (_ ∧ _)
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun x hx => h1 hx, fun x hx k hk => ?_⟩
        have := h2 _ hx k hk
        erw [hap, OpenPartialHomeomorph.lift_openEmbedding_symm] at this
        exact this
      · rintro ⟨h1, h2⟩
        refine ⟨fun x hx => ?_, fun x hx k hk => ?_⟩ <;> obtain ⟨y, rfl⟩ := hsrc hx
        · exact h1 hx
        · erw [hap, OpenPartialHomeomorph.lift_openEmbedding_symm]
          exact h2 y hx k hk
  · have hsrc : K ⊆ range Sum.inr := hKe.trans (by
      rw [OpenPartialHomeomorph.lift_openEmbedding_source]; exact image_subset_range _ _)
    refine Or.inr ⟨(fun g : N ⟶ Z => ⇑g.1) ⁻¹' {g | Set.MapsTo g (Sum.inr ⁻¹' K) e'.source ∧
      ∀ x ∈ (Sum.inr ⁻¹' K : Set N.carrier), ∀ k ≤ r,
        ‖iteratedFDeriv ℝ k (e' ∘ g ∘ e₀.symm) (e₀ x) -
          iteratedFDeriv ℝ k (e' ∘ (f ∘ Sum.inr) ∘ e₀.symm) (e₀ x)‖ < ε}, ?_, ?_⟩
    · refine (@isOpen_induced_iff _ _
        (smoothCompactOpen N.toSmoothMfld Z.toSmoothMfld) _ _).2 ⟨_, TopologicalSpace.isOpen_generateFrom_of_mem
        ⟨f ∘ Sum.inr, e₀, e', Sum.inr ⁻¹' K, r, ε, hf.comp ContMDiff.inr, he₀, he',
          IsOpenEmbedding.inr.isEmbedding.isInducing.isCompact_preimage' hK hsrc, fun x hx => ?_,
          fun x hx => hfK hx, hε, rfl⟩, rfl⟩
      have := hKe hx
      rw [OpenPartialHomeomorph.lift_openEmbedding_source] at this
      exact (Sum.inr_injective.mem_set_image).1 this
    · have hap : ∀ x : N.carrier, e₀.lift_openEmbedding (IsOpenEmbedding.inr (X := M.carrier))
          (Sum.inr x) = e₀ x := fun x => OpenPartialHomeomorph.lift_openEmbedding_apply _ _
      rw [hS]; ext g
      change (_ ∧ _) ↔ (_ ∧ _)
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun x hx => h1 hx, fun x hx k hk => ?_⟩
        have := h2 _ hx k hk
        erw [hap, OpenPartialHomeomorph.lift_openEmbedding_symm] at this
        exact this
      · rintro ⟨h1, h2⟩
        refine ⟨fun x hx => ?_, fun x hx k hk => ?_⟩ <;> obtain ⟨y, rfl⟩ := hsrc hx
        · exact h1 hx
        · erw [hap, OpenPartialHomeomorph.lift_openEmbedding_symm]
          exact h2 y hx k hk

theorem ext_inl_inr {M N Z : OrientedMfld n} {g g' : M ⊗ N ⟶ Z}
    (h : inl M N ≫ g = inl M N ≫ g') (h' : inr M N ≫ g = inr M N ≫ g') : g = g' :=
  Subtype.ext (SmoothMfld.hom_ext fun p => by
    rcases p with x | x
    · exact congrArg (fun k : M ⟶ Z => k.1 x) h
    · exact congrArg (fun k : N ⟶ Z => k.1 x) h')

theorem isEmbedding_inl_inr (M N Z : OrientedMfld n) :
    IsEmbedding fun g : M ⊗ N ⟶ Z => (inl M N ≫ g, inr M N ≫ g) := by
  have hc : Continuous fun g : M ⊗ N ⟶ Z => (inl M N ≫ g, inr M N ≫ g) :=
    ((continuous_comp M (M ⊗ N) Z).comp (continuous_const.prodMk continuous_id)).prodMk
      ((continuous_comp N (M ⊗ N) Z).comp (continuous_const.prodMk continuous_id))
  refine ⟨⟨le_antisymm hc.le_induced ?_⟩, fun g g' h =>
    ext_inl_inr (congrArg Prod.fst h) (congrArg Prod.snd h)⟩
  rw [show instTopologicalSpaceHom (M ⊗ N) Z = _ from induced_generateFrom_eq]
  refine le_generateFrom ?_
  rintro _ ⟨_, ⟨f, e, e', K, r, ε, hf, he, he', hK, hKe, hfK, hε, rfl⟩, rfl⟩
  rcases exists_isOpen_preimage_inl_inr M N Z f e e' K r ε hf he he' hK hKe hfK hε rfl with
    ⟨W, hW, hS⟩ | ⟨W, hW, hS⟩
  · exact isOpen_induced_iff.2 ⟨Prod.fst ⁻¹' W, hW.preimage continuous_fst, hS.symm⟩
  · exact isOpen_induced_iff.2 ⟨Prod.snd ⁻¹' W, hW.preimage continuous_snd, hS.symm⟩

/-- The disjoint union of two oriented manifolds. -/
theorem isBinaryDisjointUnion (M N : OrientedMfld n) :
    InfinityCat.IsBinaryDisjointUnion (points n) M N (M ⊗ N) (inl M N) (inr M N) := by
  refine ⟨⟨injective_points_map _, injective_points_map _⟩, disjoint_left.2 ?_,
    eq_univ_of_forall ?_, fun Z => isEmbedding_inl_inr M N Z,
    fun Z f g _ _ h => exists_desc f g h⟩
  · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact Sum.inr_ne_inl hy
  · rintro (x | y)
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨y, rfl⟩

/-- An oriented manifold without points is a union of no discs. -/
theorem isDiscUnion_of_isEmpty (M : OrientedMfld n) [IsEmpty M.carrier] : IsDiscUnion M :=
  ⟨0, Fin.elim0, fun a => a.elim0, eq_univ_of_forall fun x => isEmptyElim x⟩

/-- An oriented manifold without points has exactly one embedding in every manifold. -/
theorem nonempty_unique_hom_of_isEmpty (M Z : OrientedMfld n) [IsEmpty M.carrier] :
    Nonempty (Unique (M ⟶ Z)) :=
  ⟨{ default := ⟨homMk isEmptyElim
        (.of_continuous_injective_isOpenMap continuous_of_discreteTopology
          (fun x => isEmptyElim x) fun U _ => by
            rw [U.eq_empty_of_isEmpty, image_empty]; exact isOpen_empty)
        fun x => isEmptyElim x, fun x => isEmptyElim x⟩
     uniq := fun _ => Subtype.ext (SmoothMfld.hom_ext fun x => isEmptyElim x) }⟩

/-- The empty oriented manifold. -/
theorem exists_empty (n : ℕ) :
    ∃ S₀ : OrientedMfld n, IsDiscUnion S₀ ∧ IsEmpty ((points n).obj S₀) ∧
      ∀ Z : OrientedMfld n, Nonempty (Unique (S₀ ⟶ Z)) := by
  have : IsEmpty (𝟙_ (OrientedMfld n)).carrier := inferInstanceAs (IsEmpty Empty)
  exact ⟨𝟙_ _, isDiscUnion_of_isEmpty _, this, fun Z => nonempty_unique_hom_of_isEmpty _ Z⟩

/-- The disjoint union of two disjoint unions of discs is a disjoint union of discs. -/
theorem isDiscUnion_tensor {M N : OrientedMfld n} (hM : IsDiscUnion M) (hN : IsDiscUnion N) :
    IsDiscUnion (M ⊗ N) := by
  obtain ⟨k, ι, hd, hc⟩ := hM
  obtain ⟨k', ι', hd', hc'⟩ := hN
  refine ⟨k + k', fun a => Fin.addCases (fun i => ι i ≫ inl M N) (fun i => ι' i ≫ inr M N) a,
    ?_, eq_univ_of_forall ?_⟩
  · intro a b hab
    induction a using Fin.addCases with
    | left i =>
      induction b using Fin.addCases with
      | left j =>
        simp only [Fin.addCases_left]
        refine disjoint_left.2 ?_
        rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
        exact disjoint_left.1 (hd fun h => hab (congrArg _ h)) ⟨x, rfl⟩
          ⟨y, Sum.inl_injective hy⟩
      | right j =>
        simp only [Fin.addCases_left, Fin.addCases_right]
        refine disjoint_left.2 ?_
        rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
        exact Sum.inr_ne_inl hy
    | right i =>
      induction b using Fin.addCases with
      | left j =>
        simp only [Fin.addCases_left, Fin.addCases_right]
        refine disjoint_left.2 ?_
        rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
        exact Sum.inl_ne_inr hy
      | right j =>
        simp only [Fin.addCases_right]
        refine disjoint_left.2 ?_
        rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
        exact disjoint_left.1 (hd' fun h => hab (congrArg _ h)) ⟨x, rfl⟩
          ⟨y, Sum.inr_injective hy⟩
  · rintro (x | y)
    · obtain ⟨i, z, hz⟩ := mem_iUnion.1 (hc ▸ mem_univ x : x ∈ ⋃ i, range (ι i).1)
      refine mem_iUnion.2 ⟨Fin.castAdd k' i, z, ?_⟩
      simp only [Fin.addCases_left]
      exact congrArg Sum.inl hz
    · obtain ⟨i, z, hz⟩ := mem_iUnion.1 (hc' ▸ mem_univ y : y ∈ ⋃ i, range (ι' i).1)
      refine mem_iUnion.2 ⟨Fin.natAdd k i, z, ?_⟩
      simp only [Fin.addCases_right]
      exact congrArg Sum.inr hz

/-- Two disjoint unions of discs have a disjoint union that is one. -/
theorem exists_sum_of_isDiscUnion (A B : OrientedMfld n) (hA : IsDiscUnion A)
    (hB : IsDiscUnion B) : ∃ (S : OrientedMfld n) (f : A ⟶ S) (g : B ⟶ S), IsDiscUnion S ∧
      InfinityCat.IsBinaryDisjointUnion (points n) A B S f g :=
  ⟨A ⊗ B, inl A B, inr A B, isDiscUnion_tensor hA hB, isBinaryDisjointUnion A B⟩

end OrientedMfld
