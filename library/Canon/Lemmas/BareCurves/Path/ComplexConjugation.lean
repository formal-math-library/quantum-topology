/-
Complex conjugation for a totally real submanifold.
-/
import Canon.Lemmas.BareCurves.Family
import Canon.Lemmas.Manifold.FieldAlongMap
import Canon.Lemmas.Manifold.FieldExtension

/-!
# Complex conjugation for a totally real submanifold

Let a closed submanifold of half the dimension be totally real for a smooth family of almost complex
structures.  Then there is a smooth family of antilinear fields of endomorphisms that fix the
vectors tangent to the submanifold.

## Main results

* `BareCurves.exists_endoField_coordinates`: fields of endomorphisms in coordinates.
* `BareCurves.exists_endoField_forall_mem_convex`: fields of endomorphisms in given convex sets.
* `BareCurves.exists_complexConjugation`: the antilinear fields.
-/

open Bundle Manifold Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Linear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Complex conjugation for a totally real subspace. -/
private theorem coprod_comp_inverse {f : F →L[ℝ] E} {k : E →L[ℝ] E} (hk : ∀ v, k (k v) = -v)
    (h : (f.coprod (k ∘L f)).IsInvertible) :
    (∀ a, (f.coprod (-(k ∘L f)) ∘L (f.coprod (k ∘L f)).inverse) (f a) = f a) ∧
      ∀ v, (f.coprod (-(k ∘L f)) ∘L (f.coprod (k ∘L f)).inverse) (k v) =
        -k ((f.coprod (-(k ∘L f)) ∘L (f.coprod (k ∘L f)).inverse) v) := by
  have h1 (p : F × F) : (f.coprod (k ∘L f)).inverse (f p.1 + k (f p.2)) = p :=
    h.inverse_apply_self p
  refine ⟨fun a => ?_, fun v => ?_⟩
  · have h2 := h1 (a, 0)
    simp only [map_zero, add_zero] at h2
    simp [h2]
  · obtain ⟨p, rfl⟩ : ∃ p : F × F, f p.1 + k (f p.2) = v := h.surjective v
    have h2 : k (f p.1 + k (f p.2)) = f (-p.2) + k (f p.1) := by
      rw [map_add, hk, map_neg, add_comm]
    simp only [ContinuousLinearMap.comp_apply]
    rw [h1, h2, h1 (-p.2, p.1)]
    simp [hk, add_comm]

end Linear

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- Near a point the tangent vectors and the fields of endomorphisms are, in coordinates, vectors
and endomorphisms of the model space. -/
theorem exists_endoField_coordinates (x₀ : X) : ∃ φ : X → E ≃L[ℝ] E,
    (∀ x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      φ x v = (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ ⟨x, v⟩).2) ∧
    ∀ (A : ℝ → EndoField E X) (O : Set (ℝ × X)),
      O ⊆ univ ×ˢ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).baseSet →
        (ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
          (fun q : ℝ × X => TotalSpace.mk'
            (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
            (A q.1 q.2)) O ↔
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] E) ∞
          (fun q : ℝ × X => (φ q.2).conjContinuousAlgEquiv (A q.1 q.2)) O) := by
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
  let e' := trivializationAt (E →L[ℝ] E)
    (fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) x₀
  have h (x : X) : ∃ φ : E ≃L[ℝ] E, x ∈ e.baseSet →
      (∀ v : TangentSpace 𝓘(ℝ, E) x, φ v = (e ⟨x, v⟩).2) ∧
      ∀ A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
        (e' ⟨x, A⟩).2 = φ.conjContinuousAlgEquiv A := by
    by_cases hx : x ∈ e.baseSet
    · exact ⟨e.continuousLinearEquivAt ℝ x hx, fun _ => ⟨fun v => rfl,
        fun A => ContinuousLinearMap.inCoordinates_eq hx hx⟩⟩
    · exact ⟨.refl ℝ _, fun h => (hx h).elim⟩
  choose φ hφ using h
  refine ⟨φ, fun x hx => (hφ x hx).1, fun A O hO => ?_⟩
  rw [e'.contMDiffOn_iff fun q hq => ⟨(hO hq).2, (hO hq).2⟩]
  exact (and_iff_right contMDiffOn_snd).trans
    (contMDiffOn_congr fun q hq => (hφ q.2 (hO hq).2).2 _)

variable [FiniteDimensional ℝ E] [T2Space X] [SigmaCompactSpace X]

/-- Fields of endomorphisms that depend on time and lie in given convex sets. -/
theorem exists_endoField_forall_mem_convex
    {t : ∀ q : ℝ × X, Set (TangentSpace 𝓘(ℝ, E) q.2 →L[ℝ] TangentSpace 𝓘(ℝ, E) q.2)}
    (ht : ∀ q, Convex ℝ (t q)) (h : ∀ q₀, ∃ O ∈ 𝓝 q₀, ∃ A : ℝ → EndoField E X,
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun q : ℝ × X => TotalSpace.mk'
          (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
          (A q.1 q.2)) O ∧ ∀ q ∈ O, A q.1 q.2 ∈ t q) :
    ∃ A : ℝ → EndoField E X,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun q : ℝ × X => TotalSpace.mk'
          (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
          (A q.1 q.2)) ∧ ∀ q : ℝ × X, A q.1 q.2 ∈ t q := by
  choose O hO A hA hAt using h
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
    isClosed_univ (fun q => interior (O q)) (fun _ => isOpen_interior)
    fun q _ => mem_iUnion.2 ⟨q, mem_interior_iff_mem_nhds.2 (hO q)⟩
  refine ⟨fun s x => ∑ᶠ i, ρ i (s, x) • A i s x, fun q => ?_, fun q =>
    (ht q).finsum_mem (ρ.nonneg · q) (ρ.sum_eq_one (mem_univ q)) fun i hi => hAt i q <|
      interior_subset (hρ i (subset_closure hi))⟩
  refine (contMDiffAt_hom_bundle _).2 ⟨contMDiffAt_snd, ?_⟩
  have h1 := ρ.contMDiffAt_finsum (x₀ := q) (n := (⊤ : ℕ∞)) fun i hi =>
    ((contMDiffAt_hom_bundle _).1 ((hA i).contMDiffAt (mem_interior_iff_mem_nhds.1 (hρ i hi)))).2
  refine h1.congr_of_eventuallyEq (.of_forall fun p => ?_)
  let Λ : (TangentSpace 𝓘(ℝ, E) p.2 →L[ℝ] TangentSpace 𝓘(ℝ, E) p.2) →ₗ[ℝ] (E →L[ℝ] E) :=
    { toFun := ContinuousLinearMap.inCoordinates E (TangentSpace 𝓘(ℝ, E)) E (TangentSpace 𝓘(ℝ, E))
        q.2 p.2 q.2 p.2
      map_add' := fun A B => by simp [ContinuousLinearMap.inCoordinates]
      map_smul' := fun c A => by simp [ContinuousLinearMap.inCoordinates] }
  exact (Λ.toAddMonoidHom.map_finsum ((ρ.locallyFinite.point_finite p).subset fun i hi h0 =>
    hi (by simp [h0]))).trans (finsum_congr fun i => Λ.map_smul _ _)


variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] {i : M → X}

omit [T2Space X] [SigmaCompactSpace X] in
/-- Complex conjugation near a point of a totally real submanifold. -/
private theorem exists_complexConjugation_near {K : ℝ → EndoField E X}
    (h2 : ∀ t x v, K t x (K t x v) = -v)
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      fun q : ℝ × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (K q.1 q.2)) (hi : IsEmbeddedSubmanifold 𝓘(ℝ, F) 𝓘(ℝ, E) i)
    (hd : Module.finrank ℝ E = 2 * Module.finrank ℝ F)
    (hr : ∀ t m v w, (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m v : E) =
      K t (i m) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m w) → v = 0) (t₀ : ℝ) (m₀ : M) :
    ∃ O ∈ 𝓝 (t₀, i m₀), ∃ C : ℝ → EndoField E X,
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun q : ℝ × X => TotalSpace.mk'
          (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
          (C q.1 q.2)) O ∧
      ∀ q ∈ O, (∀ v, C q.1 q.2 (K q.1 q.2 v) = -K q.1 q.2 (C q.1 q.2 v)) ∧
        ∀ m, i m = q.2 → ∀ v, (show E →L[ℝ] E from C q.1 q.2) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m v) =
          mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m v := by
  obtain ⟨φ, hφ, hφA⟩ := exists_endoField_coordinates (E := E) (i m₀)
  obtain ⟨N, r, hN, hmN, hrs, hri⟩ := hi.exists_localRetraction m₀
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) (i m₀)
  set e' := trivializationAt F (TangentSpace 𝓘(ℝ, F)) m₀
  let b := Module.finBasis ℝ F
  -- the tangent spaces of the submanifold, in coordinates, and their extension
  let f (m : M) : F →L[ℝ] E := ∑ j, (LinearMap.toContinuousLinearMap (b.coord j)).smulRight
    (φ (i m) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m (e'.symm m (b j))))
  have hf : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F →L[ℝ] E) ∞ f (e'.baseSet ∩ i ⁻¹' e.baseSet) := by
    refine contMDiffOn_finsetSum fun j _ => ?_
    have h1 : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F).tangent ∞
        (fun m => (⟨m, e'.symm m (b j)⟩ : TangentBundle 𝓘(ℝ, F) M)) e'.baseSet :=
      (e'.contMDiffOn_section_iff e'.open_baseSet subset_rfl).2
        ((contMDiffOn_const (c := b j)).congr fun m hm => by rw [e'.apply_mk_symm hm])
    have h2 := contMDiff_snd.comp_contMDiffOn (e.contMDiffOn.comp ((contMDiffOn_mfderiv_along
      e'.open_baseSet hi.contMDiff.contMDiffOn h1).mono inter_subset_left)
        fun m hm => e.mem_source.2 hm.2)
    exact (ContinuousLinearMap.smulRightL ℝ F E
      (LinearMap.toContinuousLinearMap (b.coord j))).contMDiff.comp_contMDiffOn
        (h2.congr fun m hm => hφ _ hm.2 _)
  have hf' (m : M) (hm : m ∈ e'.baseSet) (a : F) :
      f m a = φ (i m) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m (e'.symm m a)) := by
    let L : F →L[ℝ] E := (φ (i m) : E →L[ℝ] E) ∘L
      (show F →L[ℝ] E from mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m) ∘L (show F →L[ℝ] F from e'.symmL ℝ m)
    have hL (a : F) : L a = φ (i m) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m (e'.symm m a)) :=
      congrArg (fun v => φ (i m) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m v)) (e'.symmL_apply hm a)
    have h3 : f m a = ∑ j, b.repr a j • L (b j) := by
      simp only [f, sum_apply, hL]
      rfl
    rw [h3, ← hL]
    conv_rhs => rw [← b.sum_repr a]
    simp only [map_sum, map_smul]
  let N' := N ∩ r ⁻¹' (e'.baseSet ∩ i ⁻¹' e.baseSet) ∩ e.baseSet
  have hN' : IsOpen N' := (hrs.continuousOn.isOpen_inter_preimage hN
    (e'.open_baseSet.inter (e.open_baseSet.preimage hi.contMDiff.continuous))).inter e.open_baseSet
  have hm₀ : i m₀ ∈ N' := by
    have h3 : i m₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
    refine ⟨⟨hmN, ?_⟩, h3⟩
    rw [mem_preimage, hri m₀ hmN]
    exact ⟨FiberBundle.mem_baseSet_trivializationAt' m₀, h3⟩
  let g (q : ℝ × X) : F →L[ℝ] E := f (r q.2)
  let κ (q : ℝ × X) : E →L[ℝ] E := (φ q.2).conjContinuousAlgEquiv (K q.1 q.2)
  have hg : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F →L[ℝ] E) ∞ g (univ ×ˢ N') :=
    (hf.comp (hrs.mono fun x hx => hx.1.1) fun x hx => hx.1.2).comp contMDiffOn_snd
      fun q hq => hq.2
  have hκ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] E) ∞ κ (univ ×ˢ N') :=
    (hφA K _ fun q hq => ⟨trivial, hq.2.2⟩).1 hK.contMDiffOn
  have hκ2 (q : ℝ × X) (v : E) : κ q (κ q v) = -v := by
    have h3 := h2 q.1 q.2 ((φ q.2).symm v)
    exact ((congrArg (fun w => φ q.2 (K q.1 q.2 w)) ((φ q.2).symm_apply_apply _)).trans
      (congrArg (φ q.2) h3)).trans
        ((map_neg (φ q.2) _).trans (congrArg Neg.neg ((φ q.2).apply_symm_apply v)))
  let L (q : ℝ × X) : F × F →L[ℝ] E := (g q).coprod (κ q ∘L g q)
  let D (q : ℝ × X) : F × F →L[ℝ] E := (g q).coprod (-(κ q ∘L g q))
  have hL : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F × F →L[ℝ] E) ∞ L (univ ×ˢ N') := by
    simp only [L, ← ContinuousLinearMap.comp_fst_add_comp_snd]
    exact (hg.clm_comp contMDiffOn_const).add ((hκ.clm_comp hg).clm_comp contMDiffOn_const)
  have hD : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, F × F →L[ℝ] E) ∞ D (univ ×ˢ N') := by
    simp only [D, ← ContinuousLinearMap.comp_fst_add_comp_snd]
    exact (hg.clm_comp contMDiffOn_const).add ((hκ.clm_comp hg).neg.clm_comp contMDiffOn_const)
  have hφm (m : M) (hm : i m ∈ N') (v : TangentSpace 𝓘(ℝ, F) m) (t : ℝ) :
      φ (i m) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m v) = g (t, i m) (e' ⟨m, v⟩).2 := by
    have hm' : m ∈ e'.baseSet := hri m hm.1.1 ▸ hm.1.2.1
    refine Eq.trans ?_ (congrArg (fun m' => f m' (e' ⟨m, v⟩).2) (hri m hm.1.1).symm)
    rw [hf' m hm', e'.symm_apply_apply_mk hm']
  have hκφ (q : ℝ × X) (v : TangentSpace 𝓘(ℝ, E) q.2) : κ q (φ q.2 v) = φ q.2 (K q.1 q.2 v) :=
    congrArg (fun w => φ q.2 (K q.1 q.2 w)) ((φ q.2).symm_apply_apply _)
  have hL₀ : (L (t₀, i m₀)).IsInvertible := by
    have h3 : m₀ ∈ e'.baseSet := FiberBundle.mem_baseSet_trivializationAt' m₀
    have h4 (a b : F) (h : g (t₀, i m₀) a = κ (t₀, i m₀) (g (t₀, i m₀) b)) : a = 0 := by
      let T := e'.continuousLinearEquivAt ℝ m₀ h3
      have h5 (a : F) : φ (i m₀) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m₀ (T.symm a)) = g (t₀, i m₀) a :=
        (hφm m₀ hm₀ _ t₀).trans (congrArg _ (T.apply_symm_apply a))
      rw [← h5, ← h5, hκφ (t₀, i m₀)] at h
      exact T.symm.map_eq_zero_iff.1 (hr t₀ m₀ _ _ ((φ (i m₀)).injective h))
    have h5 : Function.Injective (L (t₀, i m₀)) := by
      refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
      have h6 : g (t₀, i m₀) p.1 + κ (t₀, i m₀) (g (t₀, i m₀) p.2) = 0 := hp
      have h7 : p.1 = 0 := h4 p.1 (-p.2) (by
        rw [map_neg, map_neg]
        exact eq_neg_of_add_eq_zero_left h6)
      refine Prod.ext h7 (h4 p.2 0 ?_)
      rw [h7, map_zero, zero_add] at h6
      have h8 := hκ2 (t₀, i m₀) (g (t₀, i m₀) p.2)
      rw [h6, map_zero] at h8
      rw [map_zero, map_zero, ← neg_eq_zero, ← h8]
    exact ⟨(LinearMap.linearEquivOfInjective (L (t₀, i m₀) : F × F →ₗ[ℝ] E) h5
      (by rw [Module.finrank_prod, hd, two_mul])).toContinuousLinearEquiv, rfl⟩
  let O : Set (ℝ × X) := {q | q ∈ univ ×ˢ N' ∧ (L q).IsInvertible}
  let C : ℝ → EndoField E X := fun t x =>
    (φ x).conjContinuousAlgEquiv.symm (D (t, x) ∘L (L (t, x)).inverse)
  refine ⟨O, ?_, C, ?_, ?_⟩
  · have h3 : univ ×ˢ N' ∈ 𝓝 (t₀, i m₀) := (isOpen_univ.prod hN').mem_nhds ⟨trivial, hm₀⟩
    obtain ⟨T, hT⟩ := hL₀
    filter_upwards [h3, (hL.continuousOn.continuousAt h3).preimage_mem_nhds
      (hT ▸ ContinuousLinearEquiv.nhds T)] with q hq hq'
    exact ⟨hq, hq'⟩
  · refine (hφA C O fun q hq => ⟨trivial, hq.1.2.2⟩).2 ?_
    simp only [C, ContinuousAlgEquiv.apply_symm_apply]
    intro q hq
    have h3 : O ⊆ univ ×ˢ N' := fun q hq => hq.1
    exact ((hD q hq.1).mono h3).clm_comp
      (hq.2.contDiffAt_map_inverse.contMDiffAt.comp_contMDiffWithinAt q ((hL q hq.1).mono h3))
  · rintro q ⟨hq, hq'⟩
    obtain ⟨h3, h4⟩ := coprod_comp_inverse (hκ2 q) hq'
    have h5 (v : TangentSpace 𝓘(ℝ, E) q.2) :
        φ q.2 (C q.1 q.2 v) = (D q ∘L (L q).inverse) (φ q.2 v) := (φ q.2).apply_symm_apply _
    refine ⟨fun v => (φ q.2).injective ?_, fun m hm v => ?_⟩
    · rw [h5, ← hκφ, h4, ← h5, hκφ]
      exact (map_neg (φ q.2) _).symm
    · obtain ⟨t, x⟩ := q
      obtain rfl : i m = x := hm
      refine (φ (i m)).injective ((h5 _).trans ?_)
      rw [hφm m hq.2 v t]
      exact h3 _

/-- **Complex conjugation for a totally real submanifold**: a field of antilinear endomorphisms that
fix the vectors tangent to the submanifold. -/
theorem exists_complexConjugation {K : ℝ → EndoField E X} (h2 : ∀ t x v, K t x (K t x v) = -v)
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      fun q : ℝ × X => TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (K q.1 q.2)) (hi : IsEmbeddedSubmanifold 𝓘(ℝ, F) 𝓘(ℝ, E) i) (hc : IsClosed (range i))
    (hd : Module.finrank ℝ E = 2 * Module.finrank ℝ F)
    (hr : ∀ t m v w, (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m v : E) =
      K t (i m) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m w) → v = 0) :
    ∃ C : ℝ → EndoField E X,
      (ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        fun q : ℝ × X => TotalSpace.mk'
          (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
          (C q.1 q.2)) ∧
      (∀ t x v, C t x (K t x v) = -K t x (C t x v)) ∧
      ∀ t m v, C t (i m) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m v) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m v := by
  let t (q : ℝ × X) : Set (TangentSpace 𝓘(ℝ, E) q.2 →L[ℝ] TangentSpace 𝓘(ℝ, E) q.2) :=
    {A | (∀ v, A (K q.1 q.2 v) = -K q.1 q.2 (A v)) ∧
      ∀ m, i m = q.2 → ∀ v, (show E →L[ℝ] E from A) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m v) =
        mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m v}
  have ht (q : ℝ × X) : Convex ℝ (t q) := fun A hA B hB a b _ _ hab => by
    refine ⟨fun v => ?_, fun m hm v => ?_⟩
    · simp only [add_apply, smul_apply, hA.1, hB.1, map_add, map_smul, smul_neg, neg_add]
    · exact (congrArg₂ (fun v w : E => a • v + b • w) (hA.2 m hm v) (hB.2 m hm v)).trans
        (Convex.combo_self hab _)
  obtain ⟨C, hC, h⟩ := exists_endoField_forall_mem_convex (E := E) (X := X) ht fun q => by
    by_cases hq : q.2 ∈ range i
    · obtain ⟨m, hm⟩ := hq
      obtain ⟨O, hO, C, hC⟩ := exists_complexConjugation_near h2 hK hi hd hr q.1 m
      exact ⟨O, by rwa [hm] at hO, C, hC⟩
    · refine ⟨univ ×ˢ (range i)ᶜ, (isOpen_univ.prod hc.isOpen_compl).mem_nhds ⟨trivial, hq⟩,
        fun _ _ => 0, ?_, fun p hp => ⟨fun v => ?_, fun m hm => (hp.2 ⟨m, hm⟩).elim⟩⟩
      · exact ((contMDiff_zeroSection ℝ fun x : X =>
          TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x).comp contMDiff_snd).contMDiffOn
      · simp
  exact ⟨C, hC, fun t x => (h (t, x)).1, fun t m => (h (t, i m)).2 m rfl⟩

end BareCurves
