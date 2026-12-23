import Canon.Lemmas.ComplementaryLemmas.StratifiedSpace.Strata

/-!
# Perverse t-structures on stratified spaces

On a space with a finite stratification such that the closure of every stratum is a union of strata,
every perversity has a t-structure on the derived category of sheaves of modules.
-/

universe w w' w'' u

open CategoryTheory Limits Topology TopologicalSpace TopCat.Sheaf TopCat.Sheaf.Microlocal

noncomputable section

namespace ComplementaryLemmas.StratifiedSpace

variable {R : Type u} [Ring R]

/-- Presheaves of modules on a space have associated sheaves. -/
local instance (T : Type u) [TopologicalSpace T] :
    HasSheafify (Opens.grothendieckTopology T) (ModuleCat.{u} R) :=
  inferInstance

section OpenComplement

variable {S U X : TopCat.{u}} [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
  [HasDerivedCategory.{w'} (S.Sheaf (ModuleCat.{u} R))] {i : S ⟶ X} {j : U ⟶ X}

/-- The derived direct image from a subspace vanishes on every open subspace that does not meet the
subspace. -/
theorem isZero_pullback_star [HasDerivedCategory.{w''} (U.Sheaf (ModuleCat.{u} R))]
    (hj : IsOpenEmbedding j) (h : ∀ s, i s ∉ Set.range j)
    {P : DerivedCategory (S.Sheaf (ModuleCat.{u} R)) ⥤ DerivedCategory (X.Sheaf (ModuleCat.{u} R))}
    (adj : (pullback (ModuleCat.{u} R) i).mapDerivedCategory ⊣ P)
    (G : DerivedCategory (S.Sheaf (ModuleCat.{u} R))) :
    IsZero ((pullback (ModuleCat.{u} R) j).mapDerivedCategory.obj (P.obj G)) := by
  rw [IsZero.iff_id_eq_zero]
  refine ((extendByZeroAdjunction (R := R) hj).mapDerived.homEquiv _ _).symm.injective ?_
  refine (adj.homEquiv _ _).symm.injective (IsZero.eq_of_src ?_ _ _)
  exact isZero_mapDerived_obj _ (fun L ↦ isZero_of_isSupportedIn_empty fun s _ ↦
    (isZero_extendByZero_stalk hj (h s) L).of_iso ((pullbackStalkIso i s).app _)) _

end OpenComplement

variable {X : TopCat.{u}} {𝒮 : X.Stratification}

/-- The strata ordered by their closures: `v ≤ w` if `v` lies in the closure of `w`. -/
abbrev closureOrder (h : ∀ i, (𝒮.stratum i).Nonempty) : PartialOrder 𝒮.ι where
  le v w := 𝒮.stratum v ⊆ closure (𝒮.stratum w)
  le_refl _ := subset_closure
  le_trans _ _ _ huv hvw := huv.trans (closure_minimal hvw isClosed_closure)
  le_antisymm v w hvw hwv := by
    by_contra hne
    obtain ⟨x, hx⟩ := h v
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 (hvw hx) _ (𝒮.isLocallyClosed v).isOpen_coborder
      (subset_coborder hx)
    rw [coborder_eq_union_closure_compl] at hy
    exact hy.elim (fun h₁ ↦ Set.disjoint_left.1 (𝒮.pairwise_disjoint hne) h₁ hy')
      fun h₂ ↦ h₂ (hwv hy')

variable [HasDerivedCategory.{w} (X.Sheaf (ModuleCat.{u} R))]
  [∀ i, HasDerivedCategory.{w} ((TopCat.of (𝒮.stratum i)).Sheaf (ModuleCat.{u} R))]

/-- The derived direct image from a stratum `w` vanishes on every stratum that does not lie in the
closure of `w`. -/
theorem isZero_stratum_star (h : 𝒮.IsBBD) {v w : 𝒮.ι}
    (hvw : ¬ 𝒮.stratum v ⊆ closure (𝒮.stratum w))
    {P : DerivedCategory ((TopCat.of (𝒮.stratum w)).Sheaf (ModuleCat.{u} R)) ⥤
      DerivedCategory (X.Sheaf (ModuleCat.{u} R))}
    (adj : (pullback (ModuleCat.{u} R) (incl 𝒮 w)).mapDerivedCategory ⊣ P)
    (G : DerivedCategory ((TopCat.of (𝒮.stratum w)).Sheaf (ModuleCat.{u} R))) :
    IsZero ((pullback (ModuleCat.{u} R) (incl 𝒮 v)).mapDerivedCategory.obj (P.obj G)) := by
  have hv (x : 𝒮.stratum v) : x.1 ∈ (closure (𝒮.stratum w))ᶜ := fun hx ↦ by
    obtain ⟨J, hJ⟩ := h.2.2 w
    obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 (hJ ▸ hx)
    obtain rfl : v = k := by
      by_contra hne
      exact Set.disjoint_left.1 (𝒮.pairwise_disjoint hne) x.2 hxk
    exact hvw (hJ ▸ Set.subset_biUnion_of_mem hk)
  let j : TopCat.of ↥(closure (𝒮.stratum w))ᶜ ⟶ X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let f : TopCat.of (𝒮.stratum v) ⟶ TopCat.of ↥(closure (𝒮.stratum w))ᶜ :=
    TopCat.ofHom ⟨fun x ↦ ⟨x.1, hv x⟩, by fun_prop⟩
  let := HasDerivedCategory.standard ((TopCat.of ↥(closure (𝒮.stratum w))ᶜ).Sheaf (ModuleCat.{u} R))
  have hj : IsOpenEmbedding j := isClosed_closure.isOpen_compl.isOpenEmbedding_subtypeVal
  have hf : IsZero ((pullback (ModuleCat.{u} R) f).mapDerivedCategory.obj
      ((pullback (ModuleCat.{u} R) j).mapDerivedCategory.obj (P.obj G))) :=
    Functor.map_isZero _ (isZero_pullback_star hj (fun s ⟨x, hx⟩ ↦
      x.2 (((show x.1 = s.1 from hx) ▸ subset_closure s.2 :))) adj G)
  exact hf.of_iso ((NatIso.mapDerived (pullbackCompIso R f j).symm ≪≫
    Functor.mapDerivedComp _ _).app _)

instance (i : 𝒮.ι) : (extend 𝒮 R i).mapDerivedCategory.IsLeftAdjoint :=
  shriek_mapDerivedCategory_isLeftAdjoint (isClosedEmbedding_toNhd 𝒮 i) (isOpenEmbedding_nhd 𝒮 i)

instance (i : 𝒮.ι) : ((strataFunctors 𝒮 R).iUpperShriek i).CommShift ℤ :=
  (Adjunction.ofIsLeftAdjoint (extend 𝒮 R i).mapDerivedCategory).rightAdjointCommShift ℤ

instance (i : 𝒮.ι) : ((strataFunctors 𝒮 R).iUpperShriek i).IsTriangulated :=
  let adj := Adjunction.ofIsLeftAdjoint (extend 𝒮 R i).mapDerivedCategory
  letI := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  adj.isTriangulated_rightAdjoint

variable (R) in
/-- The gluing data of the strata. -/
def gluing (h : 𝒮.IsBBD) :
    letI := closureOrder h.2.1
    StrataGluing (DerivedCategory (X.Sheaf (ModuleCat.{u} R)))
      fun i : 𝒮.ι ↦ DerivedCategory ((TopCat.of (𝒮.stratum i)).Sheaf (ModuleCat.{u} R)) :=
  letI := closureOrder h.2.1
  have hR (i : 𝒮.ι) := exists_pullback_adjunction (R := R) (i := incl 𝒮 i) .subtypeVal
  have : Finite 𝒮.ι := h.1
  let F := strataFunctors 𝒮 R
  { iStar i := (pullback (ModuleCat.{u} R) (incl 𝒮 i)).mapDerivedCategory
    iShriek i := F.iUpperShriek i
    jShriek i := (extend 𝒮 R i).mapDerivedCategory
    jStar i := (hR i).choose
    adjStar i := (hR i).choose_spec.choose
    adjShriek i := F.adjShriek i
    isIso_counit i := (hR i).choose_spec.choose_spec
    isIso_unit i :=
      have h := shriekFullyFaithful (R := R) (isClosedEmbedding_toNhd 𝒮 i) (isOpenEmbedding_nhd 𝒮 i)
      have : (F.iLowerShriek i).Full := h.full
      have : (F.iLowerShriek i).Faithful := h.faithful
      (F.adjShriek i).unit_isIso_of_L_fully_faithful
    nonempty_iso_iStar i G := ⟨(F.iLowerShriekCompIso i).app G⟩
    nonempty_iso_iShriek i G := ⟨(((((F.adjShriek i).comp (hR i).choose_spec.choose).ofNatIsoLeft
      (F.iLowerShriekCompIso i)).rightAdjointUniq Adjunction.id).app G)⟩
    isZero_iStar_jShriek hvw G := F.isZero_iUpperStar_iLowerShriek (Ne.symm hvw) G
    isZero_iStar_jStar hvw G := isZero_stratum_star h hvw (hR _).choose_spec.choose G
    isZero_of_forall _ hK := isZero_of_forall_stratum 𝒮 hK
    finite_support _ := Set.toFinite _
    finite_Iic _ := Set.toFinite _ }

open DerivedCategory.TStructure (t)

/-- A complex restricts to zero on a stratum if and only if its cohomology sheaves do. -/
theorem isZero_iUpperStar_iff (F : 𝒮.StrataFunctors R) (i : 𝒮.ι)
    (K : DerivedCategory (X.Sheaf (ModuleCat.{u} R))) :
    IsZero ((F.iUpperStar i).obj K) ↔
      ∀ n, IsZero (((DerivedCategory.homologyFunctor _ n).obj K).restrictSubset (𝒮.stratum i)) := by
  refine ⟨fun h n ↦ (Functor.map_isZero (DerivedCategory.homologyFunctor _ n) h).of_iso
    (F.homologyIso i n K).symm, fun h ↦ ?_⟩
  have := (((F.iUpperStar i).obj K).isLE_iff 0).2 fun n _ ↦ (h n).of_iso (F.homologyIso i n K)
  have := (((F.iUpperStar i).obj K).isGE_iff 1).2 fun n _ ↦ (h n).of_iso (F.homologyIso i n K)
  exact t.isZero _ 0 1

/-- The degrees of `i_S^* K` are those of the restricted cohomology sheaves. -/
theorem le_iUpperStar_iff (F : 𝒮.StrataFunctors R) (i : 𝒮.ι) (n : ℤ)
    (K : DerivedCategory (X.Sheaf (ModuleCat.{u} R))) :
    t.le n ((F.iUpperStar i).obj K) ↔ ∀ m, n < m →
      IsZero (((DerivedCategory.homologyFunctor _ m).obj K).restrictSubset (𝒮.stratum i)) := by
  refine ⟨fun h m hm ↦ ?_, fun h ↦ ?_⟩
  · have : ((F.iUpperStar i).obj K).IsLE n := ⟨h⟩
    exact (((F.iUpperStar i).obj K).isZero_of_isLE n m hm).of_iso (F.homologyIso i m K).symm
  · have := (((F.iUpperStar i).obj K).isLE_iff n).2 fun m hm ↦ (h m hm).of_iso (F.homologyIso i m K)
    exact t.le_of_isLE _ n

/-- The degrees of `i_S^! K` are read off from the maps to `K` from the complexes that live on
`S`. -/
theorem ge_iUpperShriek_iff (F : 𝒮.StrataFunctors R) (i : 𝒮.ι) (n : ℤ)
    (K : DerivedCategory (X.Sheaf (ModuleCat.{u} R))) :
    t.ge n ((F.iUpperShriek i).obj K) ↔ ∀ M : DerivedCategory (X.Sheaf (ModuleCat.{u} R)),
      (∀ j, j ≠ i → IsZero ((F.iUpperStar j).obj M)) → t.le (n - 1) ((F.iUpperStar i).obj M) →
        ∀ f : M ⟶ K, f = 0 := by
  refine ⟨fun h M hM hM' f ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨L, ⟨e⟩⟩ := F.exists_iLowerShriek_iso i M hM
    have hL : t.le (n - 1) L := (t.le (n - 1)).prop_of_iso
      ((F.iUpperStar i).mapIso e.symm ≪≫ (F.iLowerShriekCompIso i).app L) hM'
    have : L.IsLE (n - 1) := ⟨hL⟩
    have : ((F.iUpperShriek i).obj K).IsGE n := ⟨h⟩
    have h₀ : e.hom ≫ f = 0 := ((F.adjShriek i).homEquiv _ _).injective
      ((t.zero _ (n - 1) n).trans (t.zero _ (n - 1) n).symm)
    exact (cancel_epi e.hom).1 (h₀.trans comp_zero.symm)
  · have := (t.isGE_iff_orthogonal (n - 1) n (by omega) ((F.iUpperShriek i).obj K)).2 fun L f hL ↦
      ((F.adjShriek i).homEquiv _ _).symm.injective
        ((h _ (fun j hj ↦ F.isZero_iUpperStar_iLowerShriek hj.symm L)
          ((t.le (n - 1)).prop_of_iso ((F.iLowerShriekCompIso i).app L).symm hL.le) _).trans
        (h _ (fun j hj ↦ F.isZero_iUpperStar_iLowerShriek hj.symm L)
          ((t.le (n - 1)).prop_of_iso ((F.iLowerShriekCompIso i).app L).symm hL.le) _).symm)
    exact t.ge_of_isGE _ n

/-- The lower half of a perversity does not depend on the choice of the functors. -/
theorem perverseLE_eq (F G : 𝒮.StrataFunctors R) (p : 𝒮.ι → ℤ) :
    F.perverseLE p = G.perverseLE p :=
  funext fun K ↦ propext <| forall_congr' fun i ↦
    (le_iUpperStar_iff F i (p i) K).trans (le_iUpperStar_iff G i (p i) K).symm

/-- The upper half of a perversity does not depend on the choice of the functors. -/
theorem perverseGE_eq (F G : 𝒮.StrataFunctors R) (p : 𝒮.ι → ℤ) :
    F.perverseGE p = G.perverseGE p := by
  refine funext fun K ↦ propext <| and_congr Iff.rfl <| forall_congr' fun i ↦ ?_
  rw [ge_iUpperShriek_iff, ge_iUpperShriek_iff]
  simp only [isZero_iUpperStar_iff, le_iUpperStar_iff]

/-- For the functors constructed above, every perversity has a t-structure. -/
theorem exists_tStructure_strataFunctors (h : 𝒮.IsBBD) (p : 𝒮.ι → ℤ) :
    ∃ s : Triangulated.TStructure (DerivedCategory (X.Sheaf (ModuleCat.{u} R))),
      s.le 0 = (strataFunctors 𝒮 R).perverseLE p ∧ s.ge 0 = (strataFunctors 𝒮 R).perverseGE p := by
  obtain ⟨s, hs, hs'⟩ : ∃ s : Triangulated.TStructure (DerivedCategory (X.Sheaf (ModuleCat.{u} R))),
      (∀ n K, s.le n K ↔ ∀ i, t.le (n + p i) (((strataFunctors 𝒮 R).iUpperStar i).obj K)) ∧
      ∀ n K, s.ge n K ↔ ∀ i, t.ge (n + p i) (((strataFunctors 𝒮 R).iUpperShriek i).obj K) :=
    letI := closureOrder h.2.1
    ⟨(gluing R h).tStructure fun i ↦ DerivedCategory.TStructure.t.shift (p i),
      fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩
  refine ⟨s, funext fun K ↦ propext ?_, funext fun K ↦ propext ?_⟩
  · simp only [hs, zero_add]
    rfl
  · refine ⟨fun hK ↦ ⟨?_, by simpa only [hs', zero_add] using hK⟩,
      fun hK ↦ by simpa only [hs', zero_add] using hK.2⟩
    have : Finite 𝒮.ι := h.1
    obtain ⟨m, hm⟩ := (Set.finite_range p).bddBelow
    have : s.IsGE K 0 := ⟨hK⟩
    have := (t.isGE_iff_orthogonal (m - 1) m (by omega) K).2 fun L f hL ↦ by
      have : s.IsLE L (-1) := ⟨(hs (-1) L).2 fun i ↦ (le_iUpperStar_iff _ i _ L).2 fun n hn ↦
        Functor.map_isZero (pullback (ModuleCat.{u} R) (incl 𝒮 i))
          (L.isZero_of_isLE (m - 1) n (by have := hm ⟨i, rfl⟩; omega))⟩
      exact s.zero f (-1) 0 (by decide)
    exact ⟨m, t.ge_of_isGE K m⟩

/-- On a space with a finite stratification such that the closure of every stratum is a union of
strata, every perversity has a t-structure. -/
theorem exists_tStructure (h : 𝒮.IsBBD) (F : 𝒮.StrataFunctors R) (p : 𝒮.ι → ℤ) :
    ∃ s : Triangulated.TStructure (DerivedCategory (X.Sheaf (ModuleCat.{u} R))),
      s.le 0 = F.perverseLE p ∧ s.ge 0 = F.perverseGE p := by
  rw [perverseLE_eq F (strataFunctors 𝒮 R), perverseGE_eq F (strataFunctors 𝒮 R)]
  exact exists_tStructure_strataFunctors h p

/-- The perversity with the constant value `a` is the standard t-structure, shifted by `a`. -/
theorem perverseLE_const (F : 𝒮.StrataFunctors R) (a : ℤ) :
    F.perverseLE (fun _ ↦ a) = t.le a := by
  refine funext fun K ↦ propext ⟨fun h ↦ ?_, fun h i ↦ (le_iUpperStar_iff F i a K).2 fun n hn ↦ ?_⟩
  · have := (K.isLE_iff a).2 fun n hn ↦ isZero_of_forall_restrictSubset 𝒮 fun i ↦
      (le_iUpperStar_iff F i a K).1 (h i) n hn
    exact t.le_of_isLE K a
  · have : K.IsLE a := ⟨h⟩
    exact Functor.map_isZero (pullback (ModuleCat.{u} R) (incl 𝒮 i)) (K.isZero_of_isLE a n hn)

/-- A larger perversity has a larger lower half. -/
theorem perverseLE_mono (F : 𝒮.StrataFunctors R) {p q : 𝒮.ι → ℤ} (h : p ≤ q) :
    F.perverseLE p ≤ F.perverseLE q :=
  fun _ hK i ↦ t.le_monotone (h i) _ (hK i)

/-- Shifting a complex by `n` moves its perversities by `n`. -/
theorem perverseLE_shift (F : 𝒮.StrataFunctors R) (p : 𝒮.ι → ℤ) (n : ℤ)
    (K : DerivedCategory (X.Sheaf (ModuleCat.{u} R))) :
    F.perverseLE p (K⟦n⟧) ↔ F.perverseLE (fun i ↦ p i + n) K := by
  have e (m : ℤ) : (DerivedCategory.homologyFunctor _ m).obj (K⟦n⟧) ≅
      (DerivedCategory.homologyFunctor _ (m + n)).obj K :=
    ((DerivedCategory.homologyFunctor (X.Sheaf (ModuleCat.{u} R)) 0).shiftIso n m (m + n)
      (add_comm n m)).app K
  refine forall_congr' fun i ↦ ?_
  rw [le_iUpperStar_iff, le_iUpperStar_iff]
  refine ⟨fun h m (hm : p i + n < m) ↦ ?_, fun h m hm ↦ ?_⟩
  · have := (h (m - n) (by omega)).of_iso
      ((pullback (ModuleCat.{u} R) (incl 𝒮 i)).mapIso (e (m - n)).symm)
    rwa [sub_add_cancel] at this
  · exact (h (m + n) (by dsimp only; omega)).of_iso
      ((pullback (ModuleCat.{u} R) (incl 𝒮 i)).mapIso (e m))

/-- The other degrees of the t-structure of a perversity. -/
theorem le_eq (F : 𝒮.StrataFunctors R) {p : 𝒮.ι → ℤ}
    {s : Triangulated.TStructure (DerivedCategory (X.Sheaf (ModuleCat.{u} R)))}
    (hs : s.le 0 = F.perverseLE p) (n : ℤ) : s.le n = F.perverseLE fun i ↦ p i + n := by
  refine funext fun K ↦ propext (Iff.trans ?_ (perverseLE_shift F p n K))
  rw [← hs]
  exact ⟨fun h ↦ s.le_shift n n 0 (by omega) K h, fun h ↦ (s.le n).prop_of_iso
    (shiftShiftNeg K n) (s.le_shift 0 (-n) n (by omega) _ h)⟩

end ComplementaryLemmas.StratifiedSpace
