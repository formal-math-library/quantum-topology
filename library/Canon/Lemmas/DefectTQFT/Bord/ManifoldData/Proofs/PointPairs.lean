/-
Pairs of points as complexes and as manifolds.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Proofs.Smoothing
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.SpheresAgree
import Canon.Lemmas.DefectTQFT.Bord.SupportPoints
import Canon.Lemmas.DefectTQFT.Gray.Realise.SignedPairs
import Canon.Lemmas.OrientedStratified.LowCoordinates
import Canon.Lemmas.OrientedStratified.PointPair

/-!
# Decorated spheres of dimension zero

* `DefectTQFT.spheresAgree_zero`
-/

open OrientedStratified Set

noncomputable section

universe u

namespace OrientedStratified

/-- The points of the oriented sphere have their signs. -/
theorem PointPair.hasTopCoordinates {S : Stratification fullSpace 0 (UnitSphere 0)}
    (hS : S.IsSphereOriented) (hT : S.IsTopOriented) (x : UnitSphere 0) :
    S.HasTopCoordinates 0 (signHomeomorph x) 0 x :=
  Stratification.hasTopCoordinates_zero_iff.2 (exists_chart hS hT x)

end OrientedStratified

namespace DefectTQFT

open StratifiedComplex

variable {D : DefectData.{u} 0} {P P' : StratifiedComplex D.Label 0}

/-- The decorated spheres of dimension zero are the pairs of a negative and a positive point. -/
theorem isSphere_zero_iff :
    D.IsSphere P ↔ ∃ u : ℤˣ → D.Label 0, IsSignedPair P fun σ => ⟨0, u σ⟩ := by
  refine ⟨fun h => exists_isSignedPair_iff.1 h.2, fun h => ⟨fun v hv => ?_,
    exists_isSignedPair_iff.2 h⟩⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hv
  have key : ∀ (Q : StratifiedComplex D.Label 1) s, Q.label s = none := fun Q s => by
    by_contra h
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 h
    have h1 := Q.card_le hy
    have h2 := (nonempty_of_mem_faces (mem_faces.2 (Option.isSome_iff_exists.2 ⟨y, hy⟩))).card_pos
    omega
  exact ⟨x, P.orient {v}, hx, Nat.zero_le _, .inl ⟨Subsingleton.elim (α := Fin 1) _ _, fun _ => rfl,
    equivalent_of_forall_label_eq_none (key _) (key _)⟩⟩

/-- The points of a signed pair are given by their signs. -/
theorem StratifiedComplex.IsSignedPair.exists_homeomorph {n : ℕ} {L : Fin (n + 1) → Type u}
    {P : StratifiedComplex L n} {Λ : ℤˣ → Σ i, L i} (hP : IsSignedPair P Λ) :
    ∃ h : P.Space ≃ₜ ℤˣ, ∀ x, h x = P.orient (P.support x.1) ∧ P.labelAt x = some (Λ (h x)) := by
  have hs : ∀ x : P.Space, ∃ v ∈ P.vertices, P.support x.1 = {v} := fun x => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 x.2.2.2.1
    exact (eq_singleton_of_label hy).1
  let f : P.Space → ℤˣ := fun x => P.orient (P.support x.1)
  have hi : Function.Injective f := fun x y hxy => by
    obtain ⟨v, hv, hxv⟩ := hs x
    obtain ⟨w, hw, hyw⟩ := hs y
    obtain ⟨z, -, -, hz⟩ := hP (f y)
    simp only [f, hxv, hyw] at hxy hz
    obtain rfl := (hz v hv hxy).trans (hz w hw rfl).symm
    exact Subtype.ext ((eq_single_of_support_subset_singleton x hxv.le).trans
      (eq_single_of_support_subset_singleton y hyw.le).symm)
  have hsurj : Function.Surjective f := fun σ => by
    obtain ⟨v, hv, ho, -⟩ := hP σ
    obtain ⟨x, hx⟩ := exists_support_eq (mem_faces.2 (Option.isSome_iff_exists.2 ⟨_, hv⟩))
    exact ⟨x, by rw [← ho, ← hx]⟩
  have : Finite P.Space := Finite.of_injective f hi
  refine ⟨{ toEquiv := .ofBijective f ⟨hi, hsurj⟩
            continuous_toFun := continuous_of_discreteTopology
            continuous_invFun := continuous_of_discreteTopology }, fun x => ⟨rfl, ?_⟩⟩
  obtain ⟨v, hv, hxv⟩ := hs x
  show P.label _ = some (Λ (P.orient (P.support x.1)))
  rw [hxv]
  exact hP.label_eq hv

/-- There are signed pairs with any two labels. -/
theorem StratifiedComplex.exists_isSignedPair {n : ℕ} {L : Fin (n + 1) → Type u}
    (u : ℤˣ → L (Fin.last n)) :
    ∃ P : StratifiedComplex L n, IsSignedPair P fun σ => ⟨Fin.last n, u σ⟩ := by
  let P : StratifiedComplex L n :=
    { label := fun s => if s = {0} then some ⟨Fin.last n, u 1⟩ else
        if s = {1} then some ⟨Fin.last n, u (-1)⟩ else none
      label_empty := by simp [eq_comm (a := (∅ : Finset ℕ))]
      finite_faces := ({{0}, {1}} : Finset (Finset ℕ)).finite_toSet.subset fun s hs => by
        simp only [Set.mem_ofPred_eq] at hs
        split_ifs at hs <;> simp_all
      isSome_of_subset := fun s t hs hts ht => by
        split_ifs at hs with h h'
        · simp [(Finset.subset_singleton_iff.1 (h ▸ hts)).resolve_left ht.ne_empty]
        · simp [(Finset.subset_singleton_iff.1 (h' ▸ hts)).resolve_left ht.ne_empty]
        · simp at hs
      card_le := fun s x hx => by
        split_ifs at hx with h h' <;> obtain rfl := Option.some_inj.1 hx <;> simp [*, Nat.add_comm]
      orient := fun s => if s = {1} then -1 else 1
      orient_eq_one := fun s h => if_neg fun hs => h ⟨Fin.last n, u (-1)⟩ (by simp [hs])
        (by simp [hs, Nat.add_comm]) }
  have hv : ∀ w ∈ P.vertices, w = 0 ∨ w = 1 := fun w hw => by
    by_contra h
    push Not at h
    simp [vertices, mem_faces, P, h.1, h.2] at hw
  refine ⟨P, fun σ => ?_⟩
  rcases Int.units_eq_one_or σ with rfl | rfl
  · refine ⟨0, by simp [P], by simp [P], fun w hw ho => (hv w hw).resolve_right ?_⟩
    rintro rfl
    simp [P] at ho
  · refine ⟨1, by simp [P], by simp [P], fun w hw ho => (hv w hw).resolve_left ?_⟩
    rintro rfl
    simp [P] at ho

section

variable {L : Fin 1 → Type u} {P : StratifiedComplex L 0} {u : ℤˣ → L 0}
  {M : Decorated fullSpace L (UnitSphere 0)}

/-- A signed pair triangulates the two points with its labels. -/
theorem StratifiedComplex.IsSignedPair.exists_isDecoratedTriangulation
    (hP : IsSignedPair P fun σ => ⟨0, u σ⟩) (hS : M.IsSphereOriented) (hT : M.IsTopOriented)
    (hM : ∀ x, M.label x = ⟨0, u (PointPair.signHomeomorph x)⟩) :
    ∃ h : P.Space ≃ₜ UnitSphere 0, P.IsDecoratedTriangulation M h := by
  obtain ⟨h, hh⟩ := hP.exists_homeomorph
  refine ⟨h.trans PointPair.signHomeomorph.symm, fun x => ?_, fun {k s} hs ht x hx => ?_⟩
  · rw [(hh x).2, hM]
    simp
  · obtain ⟨y, hy, -⟩ := ht
    obtain ⟨⟨v, -, rfl⟩, -⟩ := eq_singleton_of_label hy
    obtain rfl : k = 0 := by simpa using hs.symm
    obtain ⟨h1, c, hc, hxc, h2⟩ :=
      PointPair.exists_chart hS hT (PointPair.signHomeomorph.symm (h x))
    refine Stratification.hasTopCoordinates_zero_iff.2 ⟨h1, c, hc, hxc, h2.trans ?_⟩
    rw [PointPair.signHomeomorph.apply_symm_apply, (hh x).1, hx]

variable (u) in
/-- The two points with given labels. -/
def decoratedPair : Decorated fullSpace L (UnitSphere 0) where
  toStratification := PointPair.strat
  label x := ⟨0, u (PointPair.signHomeomorph x)⟩
  mem_stratum _ := ⟨trivial, fun i hi => absurd hi i.not_lt_zero⟩
  isLocallyConstant _ :=
    (IsLocallyConstant.of_discrete fun σ => (⟨0, u σ⟩ : Σ i, L i)).comp_continuous
      (PointPair.signHomeomorph.continuous.comp continuous_subtype_val)

/-- All top oriented pairs of points are modelled on points. -/
theorem isModelledAt_of_isTopOriented (hM : M.IsTopOriented) (x : UnitSphere 0) :
    M.IsModelledAt {T | T.IsTopOriented} x := by
  have := PointPair.discreteTopology
  let f : Euc 0 → UnitSphere 0 := fun _ => x
  have hf : Topology.IsOpenEmbedding f := .of_continuous_injective_isOpenMap continuous_const
    (Function.injective_of_subsingleton f) fun _ _ => isOpen_discrete _
  refine ⟨{ toStratification := M.toStratification.comap f hf
            label := M.label ∘ f
            mem_stratum := fun y => M.mem_stratum (f y)
            isLocallyConstant := fun j => IsLocallyConstant.of_constant _ fun _ _ => rfl },
    Stratification.isTopOriented_of_forall fun y => (hM.topOrientedAt x).of_map
      (Stratification.isOrientedIsoAt_comap M.toStratification f hf y), f, hf, ⟨0, rfl⟩, fun y =>
        ⟨Stratification.isOrientedIsoAt_comap M.toStratification f hf y, rfl⟩⟩

/-- In a triangulated pair of points there is one of each sign, with the label of that point of the
complex. -/
theorem exists_equiv_of_isDecoratedTriangulation {h : P.Space ≃ₜ UnitSphere 0}
    (hP : IsSignedPair P fun σ => ⟨0, u σ⟩) (hM : P.IsDecoratedTriangulation M h) :
    ∃ e : ℤˣ ≃ UnitSphere 0, ∀ σ, M.label (e σ) = ⟨0, u σ⟩ ∧ M.HasTopCoordinates 0 σ 0 (e σ) := by
  obtain ⟨f, hf⟩ := hP.exists_homeomorph
  refine ⟨(f.symm.trans h).toEquiv, fun σ => ?_⟩
  obtain ⟨y, rfl⟩ := f.surjective σ
  have hy : (f.symm.trans h) (f y) = h y := congrArg h (f.symm_apply_apply y)
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 y.2.2.2.1
  obtain ⟨⟨v, -, hv⟩, -, ht⟩ := eq_singleton_of_label hz
  show M.label ((f.symm.trans h) (f y)) = _ ∧ M.HasTopCoordinates 0 (f y) 0 ((f.symm.trans h) (f y))
  rw [hy]
  refine ⟨Option.some_inj.1 ((hM.labelAt_eq y).symm.trans (hf y).2), ?_⟩
  have h1 := hM.hasTopCoordinates (j := 0) (s := P.support y.1) (by rw [hv]; rfl) ht rfl
  rw [(hf y).1]
  exact Stratification.hasTopCoordinates_zero_iff.2 (Stratification.hasTopCoordinates_zero_iff.1 h1)

/-- The labels of an oriented pair of points are those of the points of the same sign of a complex
that triangulates it. -/
theorem label_point_eq {h : P.Space ≃ₜ UnitSphere 0} (hP : IsSignedPair P fun σ => ⟨0, u σ⟩)
    (hM : P.IsDecoratedTriangulation M h) (hS : M.IsSphereOriented) (hT : M.IsTopOriented)
    (σ : ℤˣ) :
    M.label (PointPair.point σ) = ⟨0, u σ⟩ := by
  obtain ⟨e, he⟩ := exists_equiv_of_isDecoratedTriangulation hP hM
  have h1 := (PointPair.hasTopCoordinates hS hT (e σ)).sign_unique (he σ).2
  rw [← (he σ).1]
  exact congrArg M.label ((congrArg PointPair.point h1.symm).trans
    (PointPair.signHomeomorph.symm_apply_apply _))

/-- Isomorphic oriented pairs of points have the same labels. -/
theorem label_point_eq_of_equivalent {M' : Decorated fullSpace L (UnitSphere 0)}
    (hS : M.IsSphereOriented) (hT : M.IsTopOriented) (hS' : M'.IsSphereOriented)
    (hT' : M'.IsTopOriented) (h : M.Equivalent M') (x : UnitSphere 0) : M'.label x = M.label x := by
  obtain ⟨k, hk⟩ := h
  have h1 := ((Stratification.hasTopCoordinates_iff_of_isIsoAt (q := 0) (hk x).1.2
    (.of_forall fun _ _ => rfl)).1 (PointPair.hasTopCoordinates hS' hT' (k x))).sign_unique
      (PointPair.hasTopCoordinates hS hT x)
  rw [← (hk x).2, PointPair.signHomeomorph.injective h1]

end

/-- Complexes that triangulate isomorphic pairs of points are isomorphic. -/
theorem equivalent_of_equivalent_pointPair {M M' : Decorated fullSpace D.Label (UnitSphere 0)}
    {h : P.Space ≃ₜ UnitSphere 0} {h' : P'.Space ≃ₜ UnitSphere 0} (hP : D.IsSphere P)
    (hP' : D.IsSphere P')
    (hM : P.IsDecoratedTriangulation M h) (hM' : P'.IsDecoratedTriangulation M' h')
    (hk : M.Equivalent M') : P.Equivalent P' := by
  obtain ⟨u, hu⟩ := isSphere_zero_iff.1 hP
  obtain ⟨u', hu'⟩ := isSphere_zero_iff.1 hP'
  obtain ⟨e, he⟩ := exists_equiv_of_isDecoratedTriangulation hu hM
  obtain ⟨e', he'⟩ := exists_equiv_of_isDecoratedTriangulation hu' hM'
  obtain ⟨k, hk⟩ := hk
  refine hu.equivalent ?_
  convert hu' using 2 with σ
  obtain ⟨τ, hτ⟩ := e'.surjective (k (e σ))
  obtain rfl : σ = τ := ((Stratification.hasTopCoordinates_iff_of_isIsoAt (q' := 0) (hk (e σ)).1.2
    (.of_forall fun _ _ => rfl)).2 (he σ).2).sign_unique (hτ ▸ (he' τ).2)
  rw [← (he σ).1, ← (he' σ).1, hτ, (hk _).2]

/-- The decorated spheres of dimension `0` agree. -/
theorem spheresAgree_zero (D : DefectData.{u} 0) (F : (adjacencyLevel.{u} 0).Maps D.Label) :
    SpheresAgree D F where
  exists_manifold P hP := by
    obtain ⟨u, hu⟩ := isSphere_zero_iff.1 hP
    exact ⟨decoratedPair u, ⟨PointPair.isFrontierFinite, PointPair.isSphereOriented,
      PointPair.isTopOriented, isModelledAt_of_isTopOriented PointPair.isTopOriented⟩,
      hu.exists_isDecoratedTriangulation PointPair.isSphereOriented PointPair.isTopOriented
        fun _ => rfl⟩
  exists_complex M hM := by
    have hu (σ) : ∃ y : D.Label 0, M.label (PointPair.signHomeomorph.symm σ) = ⟨0, y⟩ := by
      obtain ⟨i, y⟩ := M.label (PointPair.signHomeomorph.symm σ)
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact ⟨y, rfl⟩
    choose u hu using hu
    obtain ⟨P, hP⟩ := exists_isSignedPair u
    exact ⟨P, isSphere_zero_iff.2 ⟨u, hP⟩, hP.exists_isDecoratedTriangulation hM.2.1 hM.2.2.1
      fun x => by rw [← hu, Homeomorph.symm_apply_apply]⟩
  equivalent_iff hP hP' hM hM' h h' := ⟨h.equivalent_of_le_one zero_le_one hM hM' h',
    equivalent_of_equivalent_pointPair hP hP' h h'⟩

end DefectTQFT
