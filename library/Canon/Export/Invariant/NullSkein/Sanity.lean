import Canon.Export.Invariant.NullSkein
import Canon.Lemmas.QuantumRep.Radical
import Canon.Lemmas.Skein.Algebra
import Canon.Lemmas.Skein.Bracket.Span
import Canon.Lemmas.Skein.EuclideanSplit
import Canon.Lemmas.Skein.TorusPowerBasis
import Canon.Skein.CurveClass

/-!
# Tests of the null skeins

The pairing with the outside of a copy of the thickened surface exists and is unique.  The null
skeins are a two-sided ideal; over the complex numbers they are the radical of the skein module; the
plane has none but zero.  At `A ^ 4 = -1`, the first level, every non-empty link is null and the
empty link is not, when the thickened surface embeds; the longitude of the torus is a non-zero null
skein.
-/

noncomputable section

namespace Export.NullSkeinSanity

open scoped Manifold ContDiff
open Set Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- The pairing with a framed link `L'` outside a copy `j` of the thickened surface exists and is
unique, and it sends the null skeins to zero. -/
theorem existsUnique_pairing [T2Space F] (o : Manifold.Orientation I F) (R : Type*) [CommRing R]
    (A : Rˣ) {j : F × ℝ → EuclideanSpace ℝ (Fin 3)} (hj : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j)
    (hinj : Injective j)
    (ho : (Skein.thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3) j)
    (L' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (hd : Disjoint (range j) (L' : Set (EuclideanSpace ℝ (Fin 3)))) :
    (∃! f : Skein.SkeinModule (Skein.thickenedOrientation o) R A →ₗ[R]
        Skein.SkeinModule (Manifold.Orientation.euclidean 3) R A,
      ∀ L, f (Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A L) =
        Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ((L.map j).union L')) ∧
      ∀ f : Skein.SkeinModule (Skein.thickenedOrientation o) R A →ₗ[R]
          Skein.SkeinModule (Manifold.Orientation.euclidean 3) R A,
        (∀ L, f (Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A L) =
          Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ((L.map j).union L')) →
        ∀ x ∈ nullSkeins o R A, f x = 0 := by
  have hu : ∀ L, Skein.SkeinModule.unionRight (Skein.thickenedOrientation o)
      (Manifold.Orientation.euclidean 3) R A j L'
        (Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A L) = _ := fun L =>
    Skein.SkeinModule.unionRight_mk hj hinj ho hd L
  refine ⟨⟨_, hu, fun g hg => Skein.SkeinModule.hom_ext _ R A fun L => (hg L).trans (hu L).symm⟩,
    fun f hf x hx => ?_⟩
  rw [← (mem_nullSkeins_iff o x).1 hx j L' hj hinj ho hd,
    Skein.SkeinModule.hom_ext _ R A fun L => (hf L).trans (hu L).symm]

/-- Over the complex numbers the null skeins are the radical of the skein module. -/
theorem eq_radical (o : Manifold.Orientation I F) (A : ℂˣ) :
    nullSkeins o ℂ A = QuantumRep.radical (Skein.thickenedOrientation o) A := by
  ext x
  rw [mem_nullSkeins_iff, QuantumRep.mem_radical_iff]

/-- The orientation of the plane. -/
abbrev planeOrientation : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2)) :=
  Manifold.Orientation.euclidean 2

/-- At `A ^ 4 = -1` the empty link is not null, over any non-trivial ring, on a surface whose
thickening embeds in space. -/
theorem empty_notMem [T2Space F] (o : Manifold.Orientation I F) {R : Type*} [CommRing R]
    [Nontrivial R] {A : Rˣ} (hA : (A : R) ^ 4 = -1) {j : F × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hj : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j) (hinj : Injective j)
    (ho : (Skein.thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3) j) :
    Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A ∅ ∉ nullSkeins o R A := by
  intro h
  have hd : Disjoint (range j)
      ((∅ : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [Skein.FramedLink.coe_empty]
    exact disjoint_empty _
  have h0 := (mem_nullSkeins_iff _ _).1 h j ∅ hj hinj ho hd
  rw [Skein.SkeinModule.unionRight_mk hj hinj ho hd, Skein.FramedLink.union_empty,
    Skein.FramedLink.map_empty] at h0
  have := congrArg (Skein.SkeinModule.emptyIndicator (Manifold.Orientation.euclidean 3) R A hA) h0
  rw [Skein.SkeinModule.emptyIndicator_mk, map_zero, Skein.FramedLink.coe_empty] at this
  simp at this

/-- On the plane the empty link is not null at `A ^ 4 = -1`, over any non-trivial ring. -/
theorem plane_empty_notMem {R : Type*} [CommRing R] [Nontrivial R] {A : Rˣ}
    (hA : (A : R) ^ 4 = -1) :
    Skein.SkeinModule.mk (Skein.thickenedOrientation planeOrientation) R A ∅ ∉
      nullSkeins planeOrientation R A := by
  obtain ⟨j, hj, hinj, ho⟩ := QuantumRep.exists_embedding_thickened_plane
    finrank_euclideanSpace_fin planeOrientation
  exact empty_notMem _ hA hj hinj ho

/-- The plane has no null skein but zero, over any ring and for any parameter: its thickening is
space itself. -/
theorem plane_eq_bot (R : Type*) [CommRing R] (A : Rˣ) : nullSkeins planeOrientation R A = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have hd : Disjoint (range Skein.joinEuclidean)
      ((∅ : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [Skein.FramedLink.coe_empty]
    exact disjoint_empty _
  have hj := Skein.contMDiff_joinEuclidean
  have hi := Skein.injective_joinEuclidean
  have ho := Skein.preserves_joinEuclidean
  have h0 := (mem_nullSkeins_iff _ x).1 hx _ ∅ hj hi ho hd
  have e : Skein.SkeinModule.unionRight (Skein.thickenedOrientation planeOrientation)
      (Manifold.Orientation.euclidean 3) R A Skein.joinEuclidean ∅ =
      Skein.SkeinModule.map _ _ R A Skein.joinEuclidean :=
    Skein.SkeinModule.hom_ext _ R A fun L => by
      rw [Skein.SkeinModule.unionRight_mk hj hi ho hd, Skein.SkeinModule.map_mk hj hi ho,
        Skein.FramedLink.union_empty]
  rw [e] at h0
  have h1 := LinearMap.congr_fun (Skein.SkeinModule.map_comp_map_of_leftInverse (R := R) (A := A)
    Skein.contMDiff_splitEuclidean Skein.injective_splitEuclidean Skein.preserves_splitEuclidean
    hj hi ho Skein.split_joinEuclidean) x
  exact h1.symm.trans ((congrArg _ h0).trans (LinearMap.map_zero _))

/-- At `A ^ 4 = -1`, where the unknot has value zero, every non-empty link is null: this is the
first case, `r = 2`, of the vanishing of the colour `r - 1`. -/
theorem mk_mem_of_nonempty [T2Space F] (o : Manifold.Orientation I F) {R : Type*} [CommRing R]
    {A : Rˣ} (hA : (A : R) ^ 4 = -1) {L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)).Nonempty) :
    Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A L ∈ nullSkeins o R A := by
  rw [mem_nullSkeins_iff]
  intro j L' hj hinj ho hd
  rw [Skein.SkeinModule.unionRight_mk hj hinj ho hd]
  have hne : (((L.map j).union L') : Set (EuclideanSpace ℝ (Fin 3))).Nonempty := by
    rw [Skein.FramedLink.coe_map_union hj hinj ho L hd]
    exact (hL.image j).mono subset_union_left
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (Submodule.eq_top_iff'.1
    (Skein.SkeinModule.span_mk_empty (R := R) A)
    (Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ((L.map j).union L')))
  have h := congrArg
    (Skein.SkeinModule.emptyIndicator (Manifold.Orientation.euclidean 3) R A hA) hc
  rw [map_smul, Skein.SkeinModule.emptyIndicator_mk_empty,
    Skein.SkeinModule.emptyIndicator_mk_of_nonempty _ _ _ hA hne, smul_eq_mul, mul_one] at h
  rw [← hc, h, zero_smul]

/-- At `A ^ 4 = -1` a slope curve of the torus is a non-zero null skein. -/
theorem torus_curve_mem_and_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {A : Rˣ}
    (hA : (A : R) ^ 4 = -1) :
    Skein.curveClass Surface.torusOrientation R A (Skein.torusCurve 1 0) ∈
        nullSkeins Surface.torusOrientation R A ∧
      Skein.curveClass Surface.torusOrientation R A (Skein.torusCurve 1 0) ≠ 0 := by
  have hli := Skein.linearIndependent_one_pow_curveClass_torusCurve (R := R) (A := A)
  let w : Option ({u : ℤ × ℤ // Skein.TorusProductToSum.IsRep u ∧ IsCoprime u.1 u.2} × ℕ) :=
    some (⟨(1, 0), Or.inl one_pos, isCoprime_one_left⟩, 0)
  refine ⟨?_, by simpa [w] using hli.ne_zero w⟩
  refine mk_mem_of_nonempty _ hA (nonempty_iff_ne_empty.2 fun h => ?_)
  have he : Skein.curveClass Surface.torusOrientation R A (Skein.torusCurve 1 0) =
      (1 : Skein.SkeinAlgebra Surface.torusOrientation R A) :=
    congrArg (Skein.SkeinModule.mk _ R A) (Skein.FramedLink.ext (h.trans
      Skein.FramedLink.coe_empty.symm))
  exact (Option.some_ne_none _) (hli.injective (a₁ := w) (a₂ := none)
    (by simpa [w] using he))

/-- A surface with no embedding of its thickening in space has all skeins null. -/
theorem eq_top_of_forall_not (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)
    (h : ∀ j : F × ℝ → EuclideanSpace ℝ (Fin 3), ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j →
      Injective j →
      ¬ (Skein.thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3) j) :
    nullSkeins o R A = ⊤ :=
  eq_top_iff.2 fun x _ => (mem_nullSkeins_iff o x).2 fun j _ hj hinj ho _ => absurd ho (h j hj hinj)

/-- A copy of the thickened surface in itself and a link outside the copy carry null skeins to null
skeins. -/
theorem unionRight_mem [T2Space F] (o : Manifold.Orientation I F) {R : Type*} [CommRing R] {A : Rˣ}
    {φ : F × ℝ → F × ℝ} (hφ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ φ) (hi : Injective φ)
    (hp : (Skein.thickenedOrientation o).Preserves (Skein.thickenedOrientation o) φ)
    {K : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)} (hK : Disjoint (range φ) (K : Set (F × ℝ)))
    {x : Skein.SkeinModule (Skein.thickenedOrientation o) R A} (hx : x ∈ nullSkeins o R A) :
    Skein.SkeinModule.unionRight (Skein.thickenedOrientation o) (Skein.thickenedOrientation o) R A
      φ K x ∈ nullSkeins o R A := by
  rw [mem_nullSkeins_iff] at hx ⊢
  intro j L' hj hinj ho hd
  have hpj : (Skein.thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3) (j ∘ φ) :=
    fun p => (ho _).comp (hp p) ((hj _).mdifferentiableAt (by simp))
      ((hφ _).mdifferentiableAt (by simp))
  have hdd : Disjoint (range (j ∘ φ))
      (((K.map j).union L' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [Skein.FramedLink.coe_map_union hj hinj ho K hd, range_comp]
    exact ((disjoint_image_iff hinj).2 hK).union_right (hd.mono_left (image_subset_range _ _))
  refine (LinearMap.congr_fun (Skein.SkeinModule.hom_ext _ R A (g := LinearMap.comp
    (Skein.SkeinModule.unionRight _ _ R A j L') (Skein.SkeinModule.unionRight _ _ R A φ K))
    fun L => ?_) x).trans (hx _ _ (hj.comp hφ) (hinj.comp hi) hpj hdd)
  rw [LinearMap.comp_apply, Skein.SkeinModule.unionRight_mk hφ hi hp hK,
    Skein.SkeinModule.unionRight_mk hj hinj ho hd,
    Skein.SkeinModule.unionRight_mk (hj.comp hφ) (hinj.comp hi) hpj hdd]
  refine congrArg _ (Skein.FramedLink.ext ?_)
  rw [Skein.FramedLink.coe_map_union hj hinj ho _ hd,
    Skein.FramedLink.coe_map_union (hj.comp hφ) (hinj.comp hi) hpj L hdd,
    Skein.FramedLink.coe_map_union hj hinj ho K hd, Skein.FramedLink.coe_map_union hφ hi hp L hK,
    image_union, image_comp, union_assoc]

/-- The null skeins are a two-sided ideal of the skein algebra: stacking a link above or below is
putting it in the outside of a smaller copy of the thickened surface. -/
theorem mul_mem_and_mul_mem [T2Space F] (o : Manifold.Orientation I F) {R : Type*} [CommRing R]
    {A : Rˣ} {x : Skein.SkeinAlgebra o R A} (hx : x ∈ nullSkeins o R A)
    (y : Skein.SkeinAlgebra o R A) : y * x ∈ nullSkeins o R A ∧ x * y ∈ nullSkeins o R A := by
  have hu : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (id : F → F) Skein.Height.up) :=
    Skein.Height.contMDiff_prodMap_id Skein.Height.contDiff_up
  have hd : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (id : F → F) Skein.Height.down) :=
    Skein.Height.contMDiff_prodMap_id Skein.Height.contDiff_down
  have hou := Skein.thickenedOrientation_preserves_prodMap_id o Skein.Height.differentiable_up
    Skein.Height.deriv_up_pos
  have hod := Skein.thickenedOrientation_preserves_prodMap_id o Skein.Height.differentiable_down
    Skein.Height.deriv_down_pos
  have hiu : Injective (Prod.map (id : F → F) Skein.Height.up) :=
    injective_id.prodMap Skein.Height.injective_up
  have hid : Injective (Prod.map (id : F → F) Skein.Height.down) :=
    injective_id.prodMap Skein.Height.injective_down
  have hy : y ∈ Submodule.span R
      (range (Skein.SkeinModule.mk (Skein.thickenedOrientation o) R A)) := by
    rw [Skein.SkeinModule.span_range_mk]
    exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | zero => rw [zero_mul, mul_zero]; exact ⟨zero_mem _, zero_mem _⟩
  | add a b _ _ ha hb => rw [add_mul, mul_add]; exact ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
  | smul r a _ ha =>
    rw [smul_mul_assoc, mul_smul_comm]
    exact ⟨Submodule.smul_mem _ _ ha.1, Submodule.smul_mem _ _ ha.2⟩
  | mem _ h =>
    obtain ⟨Q, rfl⟩ := h
    have h1 : Disjoint (range (Prod.map (id : F → F) Skein.Height.down))
        ((Q.map (Prod.map (id : F → F) Skein.Height.up) :
          Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) := by
      rw [Skein.FramedLink.coe_map hu hiu hou Q, Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨q, -, hq⟩
      exact Skein.Height.up_ne_down q.2 p.2 (congrArg Prod.snd hq)
    have h2 : Disjoint (range (Prod.map (id : F → F) Skein.Height.up))
        ((Q.map (Prod.map (id : F → F) Skein.Height.down) :
          Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) : Set (F × ℝ)) := by
      rw [Skein.FramedLink.coe_map hd hid hod Q, Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨q, -, hq⟩
      exact Skein.Height.up_ne_down p.2 q.2 (congrArg Prod.snd hq).symm
    have e1 : Skein.SkeinAlgebra.mul o R A (Skein.SkeinModule.mk _ R A Q) =
        Skein.SkeinModule.unionRight _ _ R A _ _ := Skein.SkeinModule.hom_ext _ R A fun L => by
      rw [Skein.SkeinAlgebra.mul_apply, Skein.SkeinAlgebra.mk_mul_mk,
        Skein.SkeinModule.unionRight_mk hd hid hod h1]
      refine congrArg _ (Skein.FramedLink.ext ?_)
      rw [Skein.FramedLink.coe_stack, Skein.FramedLink.coe_map_union hd hid hod L h1,
        Skein.FramedLink.coe_map hu hiu hou Q, union_comm]
    have e2 : (Skein.SkeinAlgebra.mul o R A).flip (Skein.SkeinModule.mk _ R A Q) =
        Skein.SkeinModule.unionRight _ _ R A _ _ := Skein.SkeinModule.hom_ext _ R A fun L => by
      rw [LinearMap.flip_apply, Skein.SkeinAlgebra.mul_apply, Skein.SkeinAlgebra.mk_mul_mk,
        Skein.SkeinModule.unionRight_mk hu hiu hou h2]
      refine congrArg _ (Skein.FramedLink.ext ?_)
      rw [Skein.FramedLink.coe_stack, Skein.FramedLink.coe_map_union hu hiu hou L h2,
        Skein.FramedLink.coe_map hd hid hod Q]
    rw [← Skein.SkeinAlgebra.mul_apply, ← Skein.SkeinAlgebra.mul_apply o R A x, e1,
      ← LinearMap.flip_apply, e2]
    exact ⟨unionRight_mem o hd hid hod h1 hx, unionRight_mem o hu hiu hou h2 hx⟩

end Export.NullSkeinSanity

end
