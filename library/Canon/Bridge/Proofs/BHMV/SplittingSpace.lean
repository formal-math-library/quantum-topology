/-
The space of a Heegaard splitting as an image of the state space of the standard handlebody.
-/
import Canon.Bridge.Proofs.BHMV.RadicalEmbedding
import Canon.Bridge.Proofs.BHMV.SplittingSide
import Canon.Bridge.Proofs.Skein.ModuleHom
import Canon.Bridge.Proofs.Skein.SkeinAlgebra
import Canon.Bridge.Proofs.Skein.UnionMap
import Canon.Lemmas.WRT.SkeinOperator
import Canon.WRT.BHMVSpace
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Finiteness
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SurjectiveQuotient

/-!
# The space of a splitting and the state space of the standard handlebody

Given comparisons of the skein modules of the two parts of the library that send links to their thickenings,
the diffeomorphism of the standard handlebody onto the first handlebody of a splitting gives a
linear map of the state space onto the space of the splitting: a skein pairing to zero outside
the standard handlebody pairs to zero outside every embedded copy.  It carries the operators of
the collar to the operators of the splitting, so these are all the endomorphisms.

## Main results

* `Skein.OtherBridge.exists_thickenings_union`: thickenings of the two parts of a union;
* `WRT.HeegaardSplitting.exists_stateSpace_surjection`: the map of the state space;
* `WRT.HeegaardSplitting.skeinOperator_map_raise`: the action of the collar;
* `WRT.HeegaardSplitting.exists_stateSpace_intertwiner`: the map carries operators to operators;
* `WRT.HeegaardSplitting.exists_surjective_algHom_of_homs`: the operators are all endomorphisms.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂] [T2Space M₂]
  [BoundarylessManifold I₂ M₂]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [BoundarylessManifold J N]
  {o : Manifold.Orientation I M} {o₂ : Manifold.Orientation I₂ M₂} {o' : Manifold.Orientation J N}

/-- Two links in the sources of two embeddings have thickenings, the second in a given open set,
whose images form together a thickening of the union of the images of the links. -/
theorem exists_thickenings_union {j : M → N} (hj : ContMDiff I J ∞ j) (hinj : Injective j)
    (ho : Canon.IsOrientationPreserving o.toOther o'.toOther j) {j₂ : M₂ → N}
    (hj₂ : ContMDiff I₂ J ∞ j₂) (hinj₂ : Injective j₂)
    (ho₂ : Canon.IsOrientationPreserving o₂.toOther o'.toOther j₂)
    (L : Canon.FramedLink I M) (K : Canon.FramedLink I₂ M₂) {U : Set M₂} (hU : IsOpen U)
    (hKU : K.image ⊆ U) (hd : Disjoint (range j) (j₂ '' U))
    (h : Disjoint (L.map hj hinj ho.injective_mfderiv).image
      (K.map hj₂ hinj₂ ho₂.injective_mfderiv).image) :
    ∃ (V : FramedLink I M) (U' : FramedLink I₂ M₂) (W : FramedLink J N),
      linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) V ∧
      linkClass K = Quotient.mk (FramedLink.isotopySetoid I₂ M₂) U' ∧ (U' : Set M₂) ⊆ U ∧
      (W : Set N) = j '' (V : Set M) ∪ j₂ '' (U' : Set M₂) ∧
      linkClass ((L.map hj hinj ho.injective_mfderiv).union
        (K.map hj₂ hinj₂ ho₂.injective_mfderiv) h) =
          Quotient.mk (FramedLink.isotopySetoid J N) W := by
  obtain ⟨b, hb⟩ := exists_isGermOf (isInterior_of_boundarylessManifold L)
  obtain ⟨η, hη, hbfam⟩ := exists_pos_forall_isBandFamily hb.1
  have hfam := hbfam η hη le_rfl
  obtain ⟨c, hc⟩ := exists_isGermOf (isInterior_of_boundarylessManifold K)
  obtain ⟨ε, hε, hthin⟩ := exists_pos_forall_isBandFamily hc.1
  obtain ⟨δ, hδ, hδU⟩ := exists_pos_forall_bandSet_thinBand_subset
    (fun i => (hc.1.1 i).continuous) hc.1.2.1 hU
    (fun i s => hKU (by rw [hc.core]; exact K.proj_band_mem_image i s))
  set w := min ε δ
  have hw : 0 < w := lt_min hε hδ
  have hwfam := hthin w hw (min_le_left _ _)
  let V : FramedLink I M := ⟨bandSet (thinBand η b), _, _, hfam, rfl⟩
  let U' : FramedLink I₂ M₂ := ⟨bandSet (thinBand w c), _, _, hwfam, rfl⟩
  have hU'U : (U' : Set M₂) ⊆ U := hδU w hw (min_le_right _ _)
  have hjs : bandSet (fun i p => j (thinBand η b i p)) = j '' (V : Set M) :=
    bandSet_comp j (thinBand η b)
  have hj₂s : bandSet (fun i p => j₂ (thinBand w c i p)) = j₂ '' (U' : Set M₂) :=
    bandSet_comp j₂ (thinBand w c)
  have hdis : Disjoint (bandSet fun i p => j (thinBand η b i p))
      (bandSet fun i p => j₂ (thinBand w c i p)) := by
    rw [hjs, hj₂s]
    exact (hd.mono_left (image_subset_range _ _)).mono_right (image_mono hU'U)
  have hWfam := (hfam.comp_of_preserves hj hinj ((o.preserves_toOther_iff o' j).1 ho)).append
    (hwfam.comp_of_preserves hj₂ hinj₂ ((o₂.preserves_toOther_iff o' j₂).1 ho₂)) hdis
  let W : FramedLink J N := ⟨bandSet (Fin.append (fun i p => j (thinBand η b i p))
    fun i p => j₂ (thinBand w c i p)), _, _, hWfam, rfl⟩
  refine ⟨V, U', W, (linkClass_eq_germClass hb).trans (germClass_eq hb.1 hη hfam V rfl),
    (linkClass_eq_germClass hc).trans (germClass_eq hc.1 hw hwfam U' rfl), hU'U,
    (bandSet_append _ _).trans (congrArg₂ (· ∪ ·) hjs hj₂s), ?_⟩
  have hu := (hb.map hj hinj ho.injective_mfderiv).union
    (hc.map hj₂ hinj₂ ho₂.injective_mfderiv) h
  rw [linkClass_eq_germClass hu]
  set a : Fin (L.numComponents + K.numComponents) → ℝ :=
    Fin.append (fun _ => η) fun _ => w with ha
  have hpos : ∀ i : Fin (L.numComponents + K.numComponents), 0 < a i := fun i => by
    induction i using Fin.addCases <;> simp [ha, hη, hw]
  rw [← germClass_scale hu.1 (a := a) hpos]
  have e : (fun (i : Fin (L.numComponents + K.numComponents)) (p : ℝ × ℝ) =>
      Fin.append (fun i => j ∘ b i) (fun i => j₂ ∘ c i) i (p.1, a i * p.2)) =
      Fin.append (fun i p => j (thinBand η b i p)) fun i p => j₂ (thinBand w c i p) := by
    funext i ⟨s, t⟩
    induction i using Fin.addCases <;> simp [ha, thinBand_apply]
  exact (congrArg germClass e).trans (germClass_eq_of_isBandFamily hWfam W rfl)

end Skein.OtherBridge

namespace Canon

/-- For every point of the three-sphere and every orientation of it some parametrisation of the
complement of the point by space preserves the orientation. -/
theorem exists_chart_compl_singleton (o : ManifoldOrientation (𝓡 3) SphereThree) (q : SphereThree) :
    ∃ σ : EuclideanSpace ℝ (Fin 3) → SphereThree, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ σ ∧
      Injective σ ∧ range σ = {q}ᶜ ∧ IsOrientationPreserving (standardOrientation 3) o σ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set φ := stereographic' 3 q with hφ
  have hmem : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ SphereThree := by
    refine IsManifold.subset_maximalAtlas ?_
    exact ⟨q, rfl⟩
  have htgt : φ.target = univ := stereographic'_target q
  have hσ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (φ.symm : EuclideanSpace ℝ (Fin 3) → SphereThree) :=
    fun x => ⟨{ φ.symm.toPartialEquiv with
        open_source := φ.open_target
        open_target := φ.open_source
        contMDiffOn_toFun := contMDiffOn_symm_of_mem_maximalAtlas hmem
        contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas hmem },
      by simp [htgt], fun _ _ => rfl⟩
  have hinj : Injective (φ.symm : EuclideanSpace ℝ (Fin 3) → SphereThree) := fun a b h =>
    φ.symm.injOn (by simp [htgt]) (by simp [htgt]) h
  have hran : range (φ.symm : EuclideanSpace ℝ (Fin 3) → SphereThree) = {q}ᶜ := by
    rw [← stereographic'_source (n := 3) q, ← φ.symm_image_target_eq_source, htgt, image_univ]
  have key : ∀ {σ : EuclideanSpace ℝ (Fin 3) → SphereThree},
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ σ → PreservesOrientationAt (standardOrientation 3) o σ 0 →
        IsOrientationPreserving (standardOrientation 3) o σ := fun hl h x =>
    PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => hl.contMDiff.contMDiffAt.of_le (by simp))
      (fun y _ => bijective_differential (hl y) (by simp)) (mem_univ 0) h (mem_univ x)
  rcases preservesOrientationAt_or_neg (o := standardOrientation 3) (o' := o)
    (bijective_differential (hσ 0) (by simp)) with h | h
  · exact ⟨_, hσ, hinj, hran, key hσ h⟩
  let L := reverseAxis (1 : Fin 3)
  have hL : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (L : EuclideanSpace ℝ (Fin 3) → _) :=
    L.toDiffeomorph.isLocalDiffeomorph
  have hσL : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (φ.symm ∘ L) := fun x => (hL x).comp _ _ (hσ _)
  refine ⟨φ.symm ∘ L, hσL, hinj.comp L.injective, (L.surjective.range_comp _).trans hran,
    key hσL ?_⟩
  have hLn : PreservesOrientationAt (standardOrientation 3) (-standardOrientation 3) L 0 := by
    refine (preservesOrientationAt_or_neg (bijective_differential (hL 0) (by simp))).resolve_left
      fun hp => ?_
    have hdet := (preservesOrientation_self_iff_det_pos _ _).1
      (show PreservesOrientation (differential (𝓡 3) (𝓡 3) L 0).toLinearMap _ _ from hp)
    rw [show differential (𝓡 3) (𝓡 3) L 0 = (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] _) from by
      show mfderiv (𝓡 3) (𝓡 3) L 0 = _
      rw [mfderiv_eq_fderiv]
      exact L.fderiv, det_reverseAxis] at hdet
    norm_num at hdet
  refine PreservesOrientationAt.comp (g := φ.symm) (f := L) ?_ hLn
    (hσ.mdifferentiable (by simp) _) (hL.mdifferentiable (by simp) _)
  rw [map_zero]
  exact preservesOrientationAt_neg_left_iff.2 h

/-- An oriented embedding into the range of an oriented parametrisation lifts to an oriented
embedding into the parameters. -/
theorem exists_lift_chart {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oM : ManifoldOrientation (𝓡 3) M} {oN : ManifoldOrientation (𝓡 3) N}
    {σ : EuclideanSpace ℝ (Fin 3) → N} (hσ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ σ) (hσi : Injective σ)
    (hσo : IsOrientationPreserving (standardOrientation 3) oN σ) {j : M → N}
    (hj : ContMDiff (𝓡 3) (𝓡 3) ∞ j) (hji : Injective j) (hjo : IsOrientationPreserving oM oN j)
    (hr : range j ⊆ range σ) :
    ∃ f : M → EuclideanSpace ℝ (Fin 3), ContMDiff (𝓡 3) (𝓡 3) ∞ f ∧ Injective f ∧
      IsOrientationPreserving oM (standardOrientation 3) f ∧ σ ∘ f = j := by
  have : Nonempty (EuclideanSpace ℝ (Fin 3)) := ⟨0⟩
  set τ := IsLocalDiffeomorph.toPartialDiffeomorphOfInjective hσ hσi
  have hcomp : ∀ x, σ (τ.symm (j x)) = j x := fun x => by
    obtain ⟨z, hz⟩ := hr (mem_range_self x)
    rw [← hz]
    exact congrArg σ (Function.leftInverse_invFun hσi z)
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ (τ.symm ∘ j) := fun x =>
    (τ.symm.contMDiffOn.contMDiffAt
      (τ.open_target.mem_nhds (hr (mem_range_self x)))).comp x (hj x)
  have hσf : σ ∘ (τ.symm ∘ j) = j := funext hcomp
  refine ⟨_, hf, fun x y h => hji ((hcomp x).symm.trans ((congrArg σ h).trans (hcomp y))),
    fun x => ?_, hσf⟩
  exact PreservesOrientationAt.of_comp_left (hσo _) (hσf.symm ▸ hjo x)
    (hσ.mdifferentiable (by simp) _) (hf.mdifferentiableAt (by simp))

end Canon

namespace WRT.HeegaardSplitting

open Canon Skein.OtherBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {oF : Manifold.Orientation (𝓡 2) F} {g : ℕ}
  (s : HeegaardSplitting oF g) {A : ℂˣ}

include s in
/-- The Heegaard surface is not empty. -/
theorem nonempty_surface : Nonempty F := by
  have : ConnectedSpace (HandlebodyProfile.Surface g) :=
    (StandardSurface.isSurfaceOfType g).connectedSpace
  obtain ⟨x, hx⟩ := StandardSurface.exists_meridianVertex g
  obtain ⟨φ, -⟩ := s.exists_surfaceDiffeomorph x hx
  exact Nonempty.map φ inferInstance

variable
  (ΦL : Canon.SkeinModule s.lowerOrientation.toOther ℂ A →ₗ[ℂ]
    Skein.SkeinModule s.lowerOrientation ℂ A)
  (hΦL : ∀ L V, linkClass L = Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) s.lower) V →
    ΦL (Canon.SkeinModule.mk _ ℂ A L) = Skein.SkeinModule.mk s.lowerOrientation ℂ A V)
  (ΦS : Canon.SkeinModule s.orientation.toOther ℂ A →ₗ[ℂ]
    Skein.SkeinModule s.orientation ℂ A)
  (hΦS : ∀ L V, linkClass L = Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) SphereThree) V →
    ΦS (Canon.SkeinModule.mk _ ℂ A L) = Skein.SkeinModule.mk s.orientation ℂ A V)

/-- The inclusion of the first handlebody preserves orientation. -/
theorem isOrientationPreserving_val_lower :
    IsOrientationPreserving s.lowerOrientation.toOther s.orientation.toOther
      (Subtype.val : s.lower → SphereThree) :=
  (Manifold.Orientation.preserves_toOther_iff _ _ _).2 s.preserves_lower

/-- The inclusion of the second handlebody preserves orientation. -/
theorem isOrientationPreserving_val_upper :
    IsOrientationPreserving s.upperOrientation.toOther s.orientation.toOther
      (Subtype.val : s.upper → SphereThree) :=
  (Manifold.Orientation.preserves_toOther_iff _ _ _).2 s.preserves_upper

include hΦL hΦS in
/-- The pairing of the thickenings of links of the two sides is the thickening of their union. -/
theorem hopfPairing_hom (L : Canon.FramedLink (𝓡 3) s.lower) (K : Canon.FramedLink (𝓡 3) s.upper)
    (U : Skein.FramedLink (𝓡 3) s.upper)
    (hK : linkClass K = Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) s.upper) U)
    (h : Disjoint (L.map contMDiff_subtype_val Subtype.val_injective
        s.isOrientationPreserving_val_lower.injective_mfderiv).image
      (K.map contMDiff_subtype_val Subtype.val_injective
        s.isOrientationPreserving_val_upper.injective_mfderiv).image) :
    BHMVSpace.hopfPairing s ℂ A (ΦL (Canon.SkeinModule.mk _ ℂ A L))
        (Skein.SkeinModule.mk s.upperOrientation ℂ A U) =
      ΦS (Canon.SkeinModule.mk _ ℂ A ((L.map contMDiff_subtype_val Subtype.val_injective
        s.isOrientationPreserving_val_lower.injective_mfderiv).union
          (K.map contMDiff_subtype_val Subtype.val_injective
            s.isOrientationPreserving_val_upper.injective_mfderiv) h)) := by
  have hdis : Disjoint (range (Subtype.val : s.lower → SphereThree))
      ((Subtype.val : s.upper → SphereThree) '' univ) := by
    rw [image_univ, Subtype.range_coe, Subtype.range_coe]
    exact s.isSplittingCollar.disjoint
  obtain ⟨V, U', W, hV, hU', -, hW, hWc⟩ := exists_thickenings_union contMDiff_subtype_val
    Subtype.val_injective s.isOrientationPreserving_val_lower contMDiff_subtype_val
    Subtype.val_injective s.isOrientationPreserving_val_upper L K isOpen_univ (subset_univ _) hdis h
  rw [hΦL _ V hV, Skein.SkeinModule.mk_eq_of_isotopic _ _ _ (Quotient.exact (hK.symm.trans hU')),
    s.isUnionPairing_hopfPairing ℂ A V U' W hW, hΦS _ W hWc]

include hΦL hΦS in
/-- A copy of the handlebody in the first side lifts to space in such a way that what pairs to
zero with every link outside the lift pairs to zero with the second side. -/
theorem exists_lift_hopfPairing_eq_zero
    {e : standardHandlebodyUnion [g] → s.lower} (hes : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (hei : Injective e)
    (he : IsOrientationPreserving (standardHandlebodyOrientation [g])
      s.lowerOrientation.toOther e) :
    ∃ (f : standardHandlebodyUnion [g] → EuclideanSpace ℝ (Fin 3))
      (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hfi : Injective f)
      (hfo : IsOrientationPreserving (standardHandlebodyOrientation [g]) (standardOrientation 3) f),
      ∀ x ∈ pairingRadical ℂ A hf hfi hfo,
        BHMVSpace.hopfPairing s ℂ A (ΦL (Canon.SkeinModule.map ℂ A hes hei he x)) = 0 := by
  obtain ⟨a⟩ := s.nonempty_surface
  set q := s.bicollar (a, 0) with hq
  have hqlow : ∀ y : s.lower, (y : SphereThree) ≠ q := fun y h =>
    lt_irrefl (0 : ℝ) ((s.isSplittingCollar.mem_left_iff a 0).1 (show q ∈ s.lower from h ▸ y.2))
  have hqup : ∀ y : s.upper, (y : SphereThree) ≠ q := fun y h =>
    lt_irrefl (0 : ℝ) ((s.isSplittingCollar.mem_right_iff a 0).1 (show q ∈ s.upper from h ▸ y.2))
  obtain ⟨σ, hσ, hσi, hσr, hσo⟩ := exists_chart_compl_singleton s.orientation.toOther q
  have hLe : IsOrientationPreserving (standardHandlebodyOrientation [g]) s.orientation.toOther
      (Subtype.val ∘ e) :=
    s.isOrientationPreserving_val_lower.comp he
      (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp)) (hes.mdifferentiable (by simp))
  obtain ⟨f, hf, hfi, hfo, hσf⟩ := exists_lift_chart hσ hσi hσo (contMDiff_subtype_val.comp hes)
    (Subtype.val_injective.comp hei) hLe (by
      rw [hσr]; rintro _ ⟨u, rfl⟩; exact hqlow (e u))
  obtain ⟨f₂, hf₂, hfi₂, hfo₂, hσf₂⟩ := exists_lift_chart hσ hσi hσo contMDiff_subtype_val
    Subtype.val_injective s.isOrientationPreserving_val_upper (by
      rw [hσr]; rintro _ ⟨u, rfl⟩; exact hqup u)
  refine ⟨f, hf, hfi, hfo, fun x hx => ?_⟩
  have hxf := mem_pairingRadical.1 hx
  refine Skein.SkeinModule.hom_ext s.upperOrientation ℂ A fun U => ?_
  rw [LinearMap.zero_apply]
  obtain ⟨K, hK⟩ :=
    exists_linkClass_eq (Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) s.upper) U)
  have hd : ∀ (u : s.lower) (v : s.upper), (u : SphereThree) ≠ v := fun u v h =>
    Set.disjoint_left.1 s.isSplittingCollar.disjoint u.2 (h ▸ v.2)
  have hK₂ : Disjoint (K.map hf₂ hfi₂ hfo₂.injective_mfderiv).image (range f) := by
    rw [Canon.FramedLink.image_map, Set.disjoint_left]
    rintro _ ⟨u, -, rfl⟩ ⟨v, hv⟩
    exact hd (e v) u
      ((congrFun hσf v).symm.trans ((congrArg σ hv).trans (congrFun hσf₂ u)))
  refine (LinearMap.congr_fun (Canon.SkeinModule.hom_ext
    (g := ((BHMVSpace.hopfPairing s ℂ A).flip
      (Skein.SkeinModule.mk s.upperOrientation ℂ A U)).comp
      (ΦL.comp (Canon.SkeinModule.map ℂ A hes hei he)))
    (h := ΦS.comp ((Canon.SkeinModule.map ℂ A hσ.contMDiff hσi hσo).comp
      (Canon.SkeinModule.unionMap ℂ A hf hfi hfo (K.map hf₂ hfi₂ hfo₂.injective_mfderiv) hK₂)))
    fun L => ?_) x).trans ?_
  · simp only [LinearMap.comp_apply, LinearMap.flip_apply, Canon.SkeinModule.map_mk,
      Canon.SkeinModule.unionMap_mk]
    have hh : Disjoint ((L.map hes hei he.injective_mfderiv).map contMDiff_subtype_val
        Subtype.val_injective s.isOrientationPreserving_val_lower.injective_mfderiv).image
        (K.map contMDiff_subtype_val Subtype.val_injective
          s.isOrientationPreserving_val_upper.injective_mfderiv).image := by
      simp only [Canon.FramedLink.image_map]
      rw [Set.disjoint_left]
      rintro _ ⟨u, -, rfl⟩ ⟨v, -, hv⟩
      exact hd u v hv.symm
    rw [s.hopfPairing_hom ΦL hΦL ΦS hΦS _ K U hK hh]
    have hdm : Disjoint ((L.map hf hfi hfo.injective_mfderiv).map hσ.contMDiff hσi
        hσo.injective_mfderiv).image
        ((K.map hf₂ hfi₂ hfo₂.injective_mfderiv).map hσ.contMDiff hσi
          hσo.injective_mfderiv).image := by
      simp only [Canon.FramedLink.image_map]
      exact disjoint_image_of_injective hσi
        (((hK₂.symm.mono_left (image_subset_range _ _))).mono_right
          (Canon.FramedLink.image_map ..).superset)
    refine congrArg ΦS (congrArg _ ?_)
    rw [Canon.FramedLink.map_union_eq _ _ _ hσ.contMDiff hσi hσo.injective_mfderiv hdm]
    refine Canon.FramedLink.union_congr ?_ ?_ _ _
    · rw [Canon.FramedLink.map_map (hgf := hσ.contMDiff.comp hf) (hgfinj := hσi.comp hfi)
          (hgfimm := injective_mfderiv_comp hσ.contMDiff hf hσo.injective_mfderiv
            hfo.injective_mfderiv),
        Canon.FramedLink.map_map (hgf := contMDiff_subtype_val.comp hes)
          (hgfinj := Subtype.val_injective.comp hei) (hgfimm := hLe.injective_mfderiv)]
      exact Canon.FramedLink.map_congr _ hσf.symm
    · rw [Canon.FramedLink.map_map (hgf := hσ.contMDiff.comp hf₂) (hgfinj := hσi.comp hfi₂)
          (hgfimm := injective_mfderiv_comp hσ.contMDiff hf₂ hσo.injective_mfderiv
            hfo₂.injective_mfderiv)]
      exact Canon.FramedLink.map_congr _ hσf₂.symm
  · simp only [LinearMap.comp_apply, hxf _ hK₂, map_zero]

include hΦL hΦS in
/-- The copy of the radical of the standard handlebody pairs to zero with the second side. -/
theorem hopfPairing_eq_zero {p : ℕ} (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {e : standardHandlebodyUnion [g] → s.lower} (hes : ContMDiff (𝓡 3) (𝓡 3) ∞ e)
    (hei : Injective e)
    (he : IsOrientationPreserving (standardHandlebodyOrientation [g])
      s.lowerOrientation.toOther e)
    {x : Canon.SkeinModule (standardHandlebodyOrientation [g]) ℂ A}
    (hx : x ∈ pairingRadical ℂ A
      (contMDiff_subtype_val (I := (𝓡 3)) (U := standardHandlebodyUnion [g]))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [g])) :
    BHMVSpace.hopfPairing s ℂ A (ΦL (Canon.SkeinModule.map ℂ A hes hei he x)) = 0 := by
  obtain ⟨f, hf, hfi, hfo, h⟩ := s.exists_lift_hopfPairing_eq_zero ΦL hΦL ΦS hΦS hes hei he
  exact h x (mem_pairingRadical_of_embedding hp hA hf hfi hfo hx)

include hΦL hΦS in
/-- The skeins of the first handlebody that a copy of the radical of the standard handlebody
gives lie in the kernel of the pairing, so the diffeomorphism gives a linear map of the state
space onto the space of the splitting. -/
theorem exists_stateSpace_surjection {p : ℕ} (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower)
    (he : IsOrientationPreserving (standardHandlebodyOrientation [g])
      s.lowerOrientation.toOther e) :
    ∃ Θ : bhmvStateSpace ℂ A [g] →ₗ[ℂ] BHMVSpace s ℂ A, Surjective Θ ∧
      ∀ L V, linkClass (L.map e.contMDiff e.injective he.injective_mfderiv) =
          Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) s.lower) V →
        Θ (bhmvStateSpace.vector ℂ A L) = BHMVSpace.ofLink s ℂ A V := by
  let m : Canon.SkeinModule (standardHandlebodyOrientation [g]) ℂ A →ₗ[ℂ] BHMVSpace s ℂ A :=
    (BHMVSpace.mk s ℂ A).comp (ΦL.comp (Canon.SkeinModule.map ℂ A e.contMDiff e.injective he))
  have hm : ∀ L V, linkClass (L.map e.contMDiff e.injective he.injective_mfderiv) =
      Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) s.lower) V →
      m (Canon.SkeinModule.mk _ ℂ A L) = BHMVSpace.ofLink s ℂ A V := fun L V h => by
    simp only [m, LinearMap.comp_apply, Canon.SkeinModule.map_mk]
    rw [hΦL _ V h]
    rfl
  have hle : pairingRadical ℂ A
      (contMDiff_subtype_val (I := (𝓡 3)) (U := standardHandlebodyUnion [g]))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [g]) ≤
        LinearMap.ker m := fun x hx =>
    (Submodule.Quotient.mk_eq_zero _).2
      (s.hopfPairing_eq_zero ΦL hΦL ΦS hΦS hp hA e.contMDiff e.injective he hx)
  refine ⟨Submodule.liftQ _ m hle, ?_, hm⟩
  intro y
  obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (BHMVSpace.kernel s ℂ A) y
  obtain ⟨v, rfl⟩ := surjective_of_thickens ΦL hΦL u
  induction v using Canon.SkeinModule.induction_on with
  | h0 => exact ⟨0, by rw [map_zero, map_zero, map_zero]; rfl⟩
  | hadd a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    exact ⟨x + y, by rw [map_add, hx, hy, map_add, map_add]; rfl⟩
  | hmk r K =>
    refine ⟨r • bhmvStateSpace.vector ℂ A (K.map e.symm.contMDiff e.symm.injective
      he.symm_diffeomorph.injective_mfderiv), ?_⟩
    rw [map_smul, map_smul, map_smul]
    refine congrArg (r • ·) ?_
    show m (Canon.SkeinModule.mk _ ℂ A _) = _
    simp only [m, LinearMap.comp_apply, Canon.SkeinModule.map_mk]
    refine congrArg _ (congrArg ΦL (congrArg _ ?_))
    rw [Canon.FramedLink.map_map (hgf := e.contMDiff.comp e.symm.contMDiff)
      (hgfinj := e.injective.comp e.symm.injective)
      (hgfimm := injective_mfderiv_comp e.contMDiff e.symm.contMDiff he.injective_mfderiv
        he.symm_diffeomorph.injective_mfderiv)]
    exact (Canon.FramedLink.map_congr _ (funext e.apply_symm_apply)
      (hf' := contMDiff_id) (hinj' := injective_id)
      (himm' := fun x => by
          change Injective (mfderiv (𝓡 3) (𝓡 3) (id : s.lower → s.lower) x)
          rw [mfderiv_id]; exact injective_id)).trans
        (Canon.FramedLink.map_id_eq K)

include hΦL in
/-- A link of the thickened surface acts through the collar of the splitting on the link of a
skein below the upper half of the collar of the standard handlebody by union with its copy in
that half. -/
theorem skeinOperator_map_raise [T2Space F] [CompactSpace F]
    (π : Canon.SkeinAlgebra oF.toOther ℂ A →ₐ[ℂ] Skein.SkeinAlgebra oF ℂ A)
    (hπ : ∀ K U, thickeningClass K =
        Quotient.mk (Skein.FramedLink.isotopySetoid ((𝓡 2).prod 𝓘(ℝ)) (F × ℝ)) U →
      π (Canon.SkeinAlgebra.mk oF.toOther ℂ A K) =
        Skein.SkeinModule.mk (Skein.thickenedOrientation oF) ℂ A U)
    {e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower}
    (he : IsOrientationPreserving (standardHandlebodyOrientation [g])
      s.lowerOrientation.toOther e)
    {c : F × openUnitInterval → standardHandlebodyUnion [g]}
    (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation oF.toOther)
      (standardHandlebodyOrientation [g]) c)
    (hec : ∀ q, e (c (Canon.Skein.raise q)) = s.collar (fromThickening q))
    (L : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval))
    (K' : Canon.FramedLink (𝓡 3) (standardHandlebodyUnion [g]))
    (hdis : Disjoint K'.image (c '' (univ ×ˢ Ici middleHeight)))
    (h : Disjoint ((L.map Canon.Skein.contMDiff_raise Canon.Skein.raise_injective
        Canon.Skein.injective_mfderiv_raise).map hc.contMDiff hc.injective
          hc.injective_mfderiv).image K'.image) :
    skeinOperator s ℂ A (π (Canon.SkeinAlgebra.mk oF.toOther ℂ A L))
        (BHMVSpace.mk s ℂ A
          (ΦL (Canon.SkeinModule.map ℂ A e.contMDiff e.injective he
            (Canon.SkeinModule.mk _ ℂ A K')))) =
      BHMVSpace.mk s ℂ A (ΦL (Canon.SkeinModule.map ℂ A e.contMDiff e.injective he
        (Canon.SkeinModule.mk _ ℂ A (((L.map Canon.Skein.contMDiff_raise
          Canon.Skein.raise_injective Canon.Skein.injective_mfderiv_raise).map hc.contMDiff
            hc.injective hc.injective_mfderiv).union K' h)))) := by
  let half := middleHeight
  -- the collar of the splitting is the upper half of the collar of the standard handlebody
  have hcol : ∀ q, s.collar q = e (c (Canon.Skein.raise (toThickening q))) := fun q => by
    rw [hec, fromThickening_toThickening]
  have hraise : ∀ q : F × openUnitInterval, (Canon.Skein.raise q).2 ∈ Ioi half := fun q => by
    show (1 / 2 : ℝ) < (1 + q.2) / 2
    linarith [q.2.2.1]
  have hcolf : s.collar = e ∘ c ∘ Canon.Skein.raise ∘ toThickening := funext hcol
  have hcols : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ s.collar := by
    rw [hcolf]
    exact e.contMDiff.comp
      (hc.contMDiff.comp (Canon.Skein.contMDiff_raise.comp contMDiff_toThickening))
  have hcoli : Injective s.collar := by
    rw [hcolf]
    exact e.injective.comp
      (hc.injective.comp (Canon.Skein.raise_injective.comp toThickening_injective))
  have hcolo : IsOrientationPreserving (Skein.thickenedOrientation oF).toOther
      s.lowerOrientation.toOther s.collar := by
    rw [hcolf]
    have hr := (Canon.Skein.isOrientationPreserving_raise oF.toOther).comp
      (isOrientationPreserving_toThickening oF)
      (Canon.Skein.contMDiff_raise.mdifferentiable (by simp))
      (contMDiff_toThickening.mdifferentiable (by simp))
    have hcr := hc.isOrientationPreserving.comp hr (hc.contMDiff.mdifferentiable (by simp))
      ((Canon.Skein.contMDiff_raise.comp contMDiff_toThickening).mdifferentiable (by simp))
    exact he.comp hcr (e.mdifferentiable (by simp))
      ((hc.contMDiff.comp
        (Canon.Skein.contMDiff_raise.comp contMDiff_toThickening)).mdifferentiable (by simp))
  have hm' : ∀ K V, linkClass (K.map e.contMDiff e.injective he.injective_mfderiv) =
      Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) s.lower) V →
      BHMVSpace.ofLink s ℂ A V = BHMVSpace.mk s ℂ A (ΦL (Canon.SkeinModule.map ℂ A e.contMDiff
        e.injective he (Canon.SkeinModule.mk _ ℂ A K))) := fun K V hV => by
    rw [Canon.SkeinModule.map_mk, hΦL _ V hV]
    rfl
  let L₁ := L.map Canon.Skein.contMDiff_raise Canon.Skein.raise_injective
    Canon.Skein.injective_mfderiv_raise
  have hL₁ : L₁.image ⊆ univ ×ˢ Ioi half := by
    rw [Canon.FramedLink.image_map]
    rintro _ ⟨q, -, rfl⟩
    exact ⟨mem_univ _, hraise q⟩
  -- thickenings
  let U : Set s.lower := (e '' (c '' (univ ×ˢ Ici half)))ᶜ
  have hU : IsOpen U :=
    (e.toHomeomorph.isClosedMap _ (hc.isClosed_image_Ici half)).isOpen_compl
  have hd : Disjoint (range s.collar) (id '' U) := by
    rw [image_id, Set.disjoint_left]
    rintro _ ⟨q, rfl⟩ hq
    exact hq ⟨_, ⟨_, ⟨mem_univ _, Ioi_subset_Ici_self (hraise (toThickening q))⟩, rfl⟩,
      (hcol q).symm⟩
  have hKU : (K'.map e.contMDiff e.injective he.injective_mfderiv).image ⊆ U := by
    rw [Canon.FramedLink.image_map]
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
    exact Set.disjoint_left.1 hdis hy (e.injective hzy ▸ hz)
  have hh : Disjoint ((L.map contMDiff_fromThickening fromThickening_injective
      injective_mfderiv_fromThickening).map hcols hcoli hcolo.injective_mfderiv).image
      ((K'.map e.contMDiff e.injective he.injective_mfderiv).map contMDiff_id injective_id
        (Canon.isOrientationPreserving_id
          s.lowerOrientation.toOther).injective_mfderiv).image := by
    simp only [Canon.FramedLink.image_map]
    refine (hd.mono_left (image_subset_range _ _)).mono_right (image_mono ?_)
    simpa only [Canon.FramedLink.image_map] using hKU
  obtain ⟨V, U', W, hV, hU', hU'U, hW, hWc⟩ := exists_thickenings_union hcols hcoli hcolo
    contMDiff_id injective_id (Canon.isOrientationPreserving_id _)
    (L.map contMDiff_fromThickening fromThickening_injective injective_mfderiv_fromThickening)
    (K'.map e.contMDiff e.injective he.injective_mfderiv) hU hKU hd hh
  rw [hπ L V hV, ← hm' K' U' hU', ← hm' _ W (Eq.trans ?_ hWc)]
  rw [image_id] at hW
  · rw [BHMVSpace.ofLink, s.skeinOperator_mk,
      s.isCollarAction_collarAction ℂ A V U' W
        (hd.mono_right (by rw [image_id]; exact hU'U)) hW]
    rfl
  · refine congrArg linkClass ?_
    have hd' : Disjoint ((L₁.map hc.contMDiff hc.injective hc.injective_mfderiv).map e.contMDiff
        e.injective he.injective_mfderiv).image
        (K'.map e.contMDiff e.injective he.injective_mfderiv).image := by
      simp only [Canon.FramedLink.image_map, L₁] at h ⊢
      exact disjoint_image_of_injective (f := (e : standardHandlebodyUnion [g] → s.lower))
        e.injective h
    rw [Canon.FramedLink.map_union_eq _ _ _ e.contMDiff e.injective he.injective_mfderiv hd']
    refine Canon.FramedLink.union_congr ?_ (Canon.FramedLink.map_id_eq _).symm _ _
    rw [Canon.FramedLink.map_map (hgf := e.contMDiff.comp hc.contMDiff)
        (hgfinj := e.injective.comp hc.injective)
        (hgfimm := injective_mfderiv_comp e.contMDiff hc.contMDiff he.injective_mfderiv
          hc.injective_mfderiv),
      Canon.FramedLink.map_map
        (hgf := (e.contMDiff.comp hc.contMDiff).comp Canon.Skein.contMDiff_raise)
        (hgfinj := (e.injective.comp hc.injective).comp Canon.Skein.raise_injective)
        (hgfimm := injective_mfderiv_comp (e.contMDiff.comp hc.contMDiff)
          Canon.Skein.contMDiff_raise (injective_mfderiv_comp e.contMDiff hc.contMDiff
            he.injective_mfderiv hc.injective_mfderiv) Canon.Skein.injective_mfderiv_raise),
      Canon.FramedLink.map_map (hgf := hcols.comp contMDiff_fromThickening)
        (hgfinj := hcoli.comp fromThickening_injective)
        (hgfimm := injective_mfderiv_comp hcols contMDiff_fromThickening hcolo.injective_mfderiv
          injective_mfderiv_fromThickening)]
    exact Canon.FramedLink.map_congr _ (funext hec)

include hΦL hΦS in
/-- The operators of a splitting through the state space, for a given copy of the first handlebody
and a given collar of it: the map of the state space is that of the copy. -/
theorem exists_intertwiner_of_collar [T2Space F] [CompactSpace F]
    (π : Canon.SkeinAlgebra oF.toOther ℂ A →ₐ[ℂ] Skein.SkeinAlgebra oF ℂ A)
    (hπ : ∀ K U, thickeningClass K =
        Quotient.mk (Skein.FramedLink.isotopySetoid ((𝓡 2).prod 𝓘(ℝ)) (F × ℝ)) U →
      π (Canon.SkeinAlgebra.mk oF.toOther ℂ A K) =
        Skein.SkeinModule.mk (Skein.thickenedOrientation oF) ℂ A U)
    {p : ℕ} (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    {e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower}
    (he : IsOrientationPreserving (standardHandlebodyOrientation [g])
      s.lowerOrientation.toOther e)
    {c : F × openUnitInterval → standardHandlebodyUnion [g]}
    (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation oF.toOther)
      (standardHandlebodyOrientation [g]) c)
    (hec : ∀ q, e (c (Canon.Skein.raise q)) = s.collar (fromThickening q)) :
    ∃ Θ : bhmvStateSpace ℂ A [g] →ₗ[ℂ] BHMVSpace s ℂ A, Surjective Θ ∧
      (∀ L V, linkClass (L.map e.contMDiff e.injective he.injective_mfderiv) =
          Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) s.lower) V →
        Θ (bhmvStateSpace.vector ℂ A L) = BHMVSpace.ofLink s ℂ A V) ∧
      ∀ Φ : Canon.SkeinAlgebra oF.toOther ℂ A →ₐ[ℂ] Module.End ℂ (bhmvStateSpace ℂ A [g]),
        (∀ L, IsTQFTOperator hc L (Φ (Canon.SkeinAlgebra.mk oF.toOther ℂ A L))) →
          ∀ x v, skeinOperator s ℂ A (π x) (Θ v) = Θ (Φ x v) := by
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator ℂ A
  obtain ⟨Θ, hΘs, hΘ⟩ := s.exists_stateSpace_surjection ΦL hΦL ΦS hΦS hp hA e he
  refine ⟨Θ, hΘs, hΘ, fun Φ hΦ => ?_⟩
  let half : openUnitInterval := middleHeight
  have key : ∀ L v, ρ (π (Canon.SkeinAlgebra.mk oF.toOther ℂ A L)) (Θ v) =
      Θ (Φ (Canon.SkeinAlgebra.mk oF.toOther ℂ A L) v) := by
    intro L
    refine LinearMap.congr_fun (f := (ρ (π (Canon.SkeinAlgebra.mk oF.toOther ℂ A L))).comp Θ)
      (g := Θ.comp (Φ (Canon.SkeinAlgebra.mk oF.toOther ℂ A L)))
      (Submodule.linearMap_qext _ (Canon.SkeinModule.hom_ext fun K => ?_))
    show ρ _ (Θ (bhmvStateSpace.vector ℂ A K)) = Θ (Φ _ (bhmvStateSpace.vector ℂ A K))
    obtain ⟨K', hK', hdis⟩ := hc.exists_vector_eq_disjoint (R := ℂ) (A := A) half K
    let L₁ := L.map Canon.Skein.contMDiff_raise Canon.Skein.raise_injective
      Canon.Skein.injective_mfderiv_raise
    have hraise : ∀ q : F × openUnitInterval, (Canon.Skein.raise q).2 ∈ Ioi half := fun q => by
      show (1 / 2 : ℝ) < (1 + q.2) / 2
      linarith [q.2.2.1]
    have hL₁ : L₁.image ⊆ univ ×ˢ Ioi half := by
      rw [Canon.FramedLink.image_map]
      rintro _ ⟨q, -, rfl⟩
      exact ⟨mem_univ _, hraise q⟩
    have er : Canon.SkeinAlgebra.mk oF.toOther ℂ A L = Canon.SkeinAlgebra.mk oF.toOther ℂ A L₁ := by
      refine (Canon.SkeinAlgebra.mk_eq_of_isIsotopic _ ℂ A ?_).symm
      show (L.map _ _ _).IsIsotopic L
      rw [L.map_congr Canon.Skein.raise_eq_vmap]
      exact Canon.FramedLink.isIsotopic_map_vmap Canon.Skein.upperHalf L
    have h : Disjoint (L₁.map hc.contMDiff hc.injective hc.injective_mfderiv).image K'.image := by
      rw [Canon.FramedLink.image_map]
      exact hdis.symm.mono_left (image_mono (hL₁.trans (prod_mono Subset.rfl Ioi_subset_Ici_self)))
    have hm : ∀ K, Θ (bhmvStateSpace.vector ℂ A K) = BHMVSpace.mk s ℂ A
        (ΦL (Canon.SkeinModule.map ℂ A e.contMDiff e.injective he
          (Canon.SkeinModule.mk _ ℂ A K))) := fun K => by
      obtain ⟨V, hV⟩ := Quotient.exists_rep
        (linkClass (K.map e.contMDiff e.injective he.injective_mfderiv))
      rw [Canon.SkeinModule.map_mk, hΘ K V hV.symm, hΦL _ V hV.symm]
      rfl
    rw [hK', hm, hρ, s.skeinOperator_map_raise ΦL hΦL π hπ he hc hec L K' hdis h, ← hm, er,
      hΦ L₁ half K' hL₁ hdis h]
  have key' : ∀ x v, ρ (π x) (Θ v) = Θ (Φ x v) := fun x v => by
    induction x using Canon.SkeinAlgebra.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp [ha, hb]
    | hmk r L => simp [key L v]
  exact fun x v => (congrArg (fun T : Module.End ℂ _ => T (Θ v)) (hρ (π x))).symm.trans (key' x v)

include hΦL hΦS in
/-- **The operators of a splitting through the state space.**  For a boundary collar of the
standard handlebody the space of the splitting is an image of the state space, compatibly with
the operators of the two collars. -/
theorem exists_stateSpace_intertwiner [T2Space F] [CompactSpace F]
    (π : Canon.SkeinAlgebra oF.toOther ℂ A →ₐ[ℂ] Skein.SkeinAlgebra oF ℂ A)
    (hπ : ∀ K U, thickeningClass K =
        Quotient.mk (Skein.FramedLink.isotopySetoid ((𝓡 2).prod 𝓘(ℝ)) (F × ℝ)) U →
      π (Canon.SkeinAlgebra.mk oF.toOther ℂ A K) =
        Skein.SkeinModule.mk (Skein.thickenedOrientation oF) ℂ A U)
    {p : ℕ} (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    ∃ (c : F × openUnitInterval → standardHandlebodyUnion [g])
      (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation oF.toOther)
        (standardHandlebodyOrientation [g]) c)
      (Θ : bhmvStateSpace ℂ A [g] →ₗ[ℂ] BHMVSpace s ℂ A), Surjective Θ ∧
      ∀ Φ : Canon.SkeinAlgebra oF.toOther ℂ A →ₐ[ℂ] Module.End ℂ (bhmvStateSpace ℂ A [g]),
        (∀ L, IsTQFTOperator hc L (Φ (Canon.SkeinAlgebra.mk oF.toOther ℂ A L))) →
          ∀ x v, skeinOperator s ℂ A (π x) (Θ v) = Θ (Φ x v) := by
  obtain ⟨e, he⟩ := s.exists_sideDiffeomorph
  obtain ⟨c, hc, hec⟩ := s.exists_isBoundaryCollar he
  obtain ⟨Θ, hΘs, -, hΘ⟩ :=
    s.exists_intertwiner_of_collar ΦL hΦL ΦS hΦS π hπ hp hA he hc hec
  exact ⟨c, hc, Θ, hΘs, hΘ⟩

include hΦL hΦS in
/-- **The operators of a splitting are all endomorphisms**, given comparisons of skein modules
that thicken links: every endomorphism of the state space of the standard handlebody is the
operator of a skein of the collar, and the space of the splitting is an image of that space. -/
theorem exists_surjective_algHom_of_homs [T2Space F] [CompactSpace F]
    (π : Canon.SkeinAlgebra oF.toOther ℂ A →ₐ[ℂ] Skein.SkeinAlgebra oF ℂ A)
    (hπ : ∀ K U, thickeningClass K =
        Quotient.mk (Skein.FramedLink.isotopySetoid ((𝓡 2).prod 𝓘(ℝ)) (F × ℝ)) U →
      π (Canon.SkeinAlgebra.mk oF.toOther ℂ A K) =
        Skein.SkeinModule.mk (Skein.thickenedOrientation oF) ℂ A U)
    {p : ℕ} (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) :
    ∃ ρ : Skein.SkeinAlgebra oF ℂ A →ₐ[ℂ] Module.End ℂ (BHMVSpace s ℂ A),
      (∀ x, ρ x = skeinOperator s ℂ A x) ∧ Surjective ρ := by
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator ℂ A
  refine ⟨ρ, hρ, ?_⟩
  obtain ⟨c, hc, Θ, hΘs, hΘ⟩ := s.exists_stateSpace_intertwiner ΦL hΦL ΦS hΦS π hπ hp hA
  have hA' : IsPrimitiveRoot A (2 * p) := IsPrimitiveRoot.coe_units_iff.1 hA
  have : Module.Finite ℂ (bhmvStateSpace ℂ A [g]) := BHMVPlanar.finite_bhmvStateSpace
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * p, by omega, hA'.pow_eq_one⟩)
    (hA'.pow_ne_one_of_pos_of_lt (by norm_num) (by omega)) [g]
  obtain ⟨Φ, hΦs, hΦ⟩ := BHMVPlanar.exists_surjective_algHom_isTQFTOperator hp hA hc
  intro T
  obtain ⟨σ, hσ⟩ := Θ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hΘs)
  obtain ⟨y, hy⟩ := hΦs ((σ.comp T).comp Θ)
  refine ⟨π y, LinearMap.ext fun w => ?_⟩
  obtain ⟨v, rfl⟩ := hΘs w
  rw [hρ, hΘ Φ hΦ, hy]
  exact LinearMap.congr_fun hσ (T (Θ v))

end WRT.HeegaardSplitting

end
