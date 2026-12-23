/-
The linking matrix of a tangle read in the cobordism which it presents.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.TangleHomology

/-!
# The linking matrix read in the cobordism

When a bottom-top tangle presents a cobordism `M`, the exterior of the tangle is a copy of `M` in
which the classes of the longitudes and the meridians are those of the based loops of the two
surfaces.  So the linking matrix of the tangle expands these classes of `M`, and two tangles in
homology cubes which present the same cobordism have the same linking matrix.

## Main results

* `FiniteTypeFoundations.BottomTopTangle.IsLinkingMatrix.classes`: the expansion in `H₁(M; ℤ)`.
* `FiniteTypeFoundations.BottomTopTangle.IsLinkingMatrix.eq_of_presents`: independence of the
  tangle.
-/

open Set Topology SingularHomology
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

/-- Loops which correspond pointwise under a map have corresponding classes. -/
theorem firstHomologyMap_loopClassInt_of_forall {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (G : C(X, Y)) {x : X} {y : Y} {γ : Path x x} {γ' : Path y y}
    (h : ∀ s, G (γ s) = γ' s) :
    firstHomologyMap G (loopClassInt γ) = loopClassInt γ' := by
  obtain rfl : G x = y := by simpa using h 0
  rw [show γ' = γ.map G.continuous from Path.ext (funext fun s => (h s).symm)]
  exact firstHomologyMap_loopClassInt G γ

namespace Cobordism

variable {g f : ℕ} (M : Cobordism g f)

/-- The class in `M` of the loop of a surface which stands for the longitude of a component. -/
def longitudeClass : ArcIndex g f → firstHomology M.carrier
  | .inl i => firstHomologyMap M.top (loopClassInt (alphaLoop i))
  | .inr i => firstHomologyMap M.bottom (loopClassInt (betaLoop i))

/-- The class in `M` of the loop of a surface which stands for the meridian of a component. -/
def meridianClass : ArcIndex g f → firstHomology M.carrier
  | .inl i => firstHomologyMap M.top (loopClassInt (betaLoop i))
  | .inr i => firstHomologyMap M.bottom (loopClassInt (alphaLoop i))

end Cobordism

namespace BottomTopTangle

variable {g f : ℕ} {T : BottomTopTangle g f}

theorem dugFace_subset_exterior (top : Bool) : T.dugFace top ⊆ T.exterior := by
  rintro x (⟨-, hx⟩ | hx)
  · exact hx
  · obtain ⟨a, hx⟩ := mem_iUnion.1 hx
    obtain ⟨-, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact T.tube_mem_exterior a p (ge_of_eq hp)

/-- Loops of the exterior homotopic within a part of it have the same class. -/
theorem exteriorClass_eq_of_homotopicWithin {S : Set T.carrier} (hS : S ⊆ T.exterior)
    {x : T.exterior} {γ γ' : Path x x}
    (h : HomotopicWithin S (x : T.carrier) (fun s => (γ s : T.carrier))
      (fun s => (γ' s : T.carrier))) :
    loopClassInt γ = loopClassInt γ' := by
  obtain ⟨F, h0, h1, hends, hmem⟩ := h
  have e : γ.Homotopic γ' :=
    ⟨⟨⟨⟨fun p => ⟨F p, hS (hmem p)⟩, F.continuous.subtype_mk _⟩, fun s => Subtype.ext (h0 s),
      fun s => Subtype.ext (h1 s)⟩, fun t s hs => Subtype.ext (by
        rcases hs with rfl | rfl
        · exact ((hends t).1).trans (congrArg Subtype.val γ.source).symm
        · exact ((hends t).2).trans (congrArg Subtype.val γ.target).symm)⟩⟩
  unfold loopClassInt
  rw [Path.Homotopic.Quotient.eq.2 e]

/-- A cobordism is presented through a homeomorphism with the exterior which carries the loops
of the surfaces to longitudes and meridians, up to homology, and is the evident one on the bottom
surface. -/
theorem Presents.exists_map {M : Cobordism g f} (h : T.Presents M) :
    ∃ J : M.carrier ≃ₜ T.exterior,
      (∀ a, firstHomologyMap J (M.longitudeClass a) = T.exteriorClass (T.longitude a) ∧
        firstHomologyMap J (M.meridianClass a) = T.exteriorClass (T.meridian a)) ∧
      (∀ (q : standardSurface f) (q' : standardSurface 0),
        (q' : Space) = q → (J (M.bottom q) : T.carrier) = T.bottom q') ∧
      ∀ (i : Fin f) (t : I) (θ : ℝ) (q : standardSurface f),
        (q : Space) = handleTubePoint i t θ → (J (M.bottom q) : T.carrier) =
          T.tube (.inr i) (TubeDomain.of t (Circle.exp θ) (by rw [Circle.norm_coe]; norm_num)) := by
  obtain ⟨j, hj, hr, -, hflat, htube, -, htop⟩ := h
  let J : M.carrier ≃ₜ T.exterior := hj.toHomeomorph.trans (Homeomorph.setCongr hr)
  have hJ : ∀ x, (J x : T.carrier) = j x := fun _ => rfl
  refine ⟨J, ?_, hflat, htube⟩
  have mapmap : ∀ {n : ℕ} (m : C(standardSurface n, M.carrier)) (c : firstHomology _),
      firstHomologyMap (J : C(M.carrier, T.exterior)) (firstHomologyMap m c) =
        firstHomologyMap ((J : C(M.carrier, T.exterior)).comp m) c :=
    fun m c => (integralH1.map_comp_apply (J : C(M.carrier, T.exterior)) m c).symm
  have top_case : ∀ (i : Fin g) (ℓ : Path (surfaceBasepoint g) (surfaceBasepoint g))
      (ℓ' : Path (T.basePoint (.inl i)) (T.basePoint (.inl i))),
      HomotopicWithin (T.dugFace true) (T.basePoint (.inl i) : T.carrier)
        (fun s => j (M.top (ℓ s))) (fun s => ℓ' s) →
      firstHomologyMap (J : C(M.carrier, T.exterior))
        (firstHomologyMap M.top (loopClassInt ℓ)) = T.exteriorClass ℓ' := by
    intro i ℓ ℓ' hw
    have hb : J (M.top (surfaceBasepoint g)) = T.basePoint (.inl i) := by
      obtain ⟨F, h0, -, hends, -⟩ := hw
      refine Subtype.ext ?_
      have := (h0 0).symm.trans (hends 0).1
      simp only [ℓ.source] at this
      exact this
    let μ := (ℓ.map ((J : C(M.carrier, T.exterior)).comp M.top).continuous).cast hb.symm hb.symm
    rw [mapmap, firstHomologyMap_loopClassInt_of_forall _ (γ' := μ) fun _ => rfl]
    exact exteriorClass_eq_of_homotopicWithin (dugFace_subset_exterior true) hw
  -- the loops of the bottom surface are carried pointwise
  have happ : ∀ (i : Fin f) (e : Bool) (t : I),
      J (M.bottom (footApproach i (!e) t)) = T.approach (.inr i) e t := by
    intro i e t
    have hx : |(t : ℝ) * pairPoint f i (!e)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg t.2.1]
      exact mul_le_one₀ t.2.2 (abs_nonneg _) (abs_pairPoint_le i _)
    have hy : (-1 : ℝ) + (t : ℝ) * (11 / 12) ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    refine Subtype.ext ((hflat (footApproach i (!e) t)
      (squarePoint ((t : ℝ) * pairPoint f i (!e)) (-1 + (t : ℝ) * (11 / 12))) ?_).trans ?_)
    · refine PiLp.ext fun k => ?_
      fin_cases k <;> simp [squarePoint, footApproach, projIcc_of_mem _ (abs_le.1 hx),
        projIcc_of_mem _ hy]
    · cases e <;> rfl
  have hpar : ∀ (i : Fin f) (t : I),
      J (M.bottom (handleParallel i t)) = T.parallel (.inr i) t := by
    intro i t
    refine Subtype.ext ((htube i t 0 _ rfl).trans ?_)
    exact congrArg (T.tube (.inr i)) (Prod.ext rfl (Subtype.ext (by simp [TubeDomain.of])))
  have hcirc : ∀ (i : Fin f) (t : I),
      J (M.bottom (footCircle i t)) = T.endCircle (.inr i) t := fun i t =>
    Subtype.ext (htube i 1 (2 * Real.pi * t) _ rfl)
  rintro (i | i)
  · exact ⟨top_case i _ _ (htop i).1, top_case i _ _ (htop i).2⟩
  · refine ⟨(mapmap _ _).trans (firstHomologyMap_loopClassInt_of_forall _ fun s => ?_),
      (mapmap _ _).trans (firstHomologyMap_loopClassInt_of_forall _ fun s => ?_)⟩
    · simp only [betaLoop, longitude, Path.trans_apply, Path.symm_apply, ContinuousMap.comp_apply]
      split_ifs
      · exact happ i false _
      · exact hpar i _
      · exact happ i true _
    · simp only [alphaLoop, meridian, Path.trans_apply, Path.symm_apply, ContinuousMap.comp_apply]
      split_ifs
      · exact happ i true _
      · exact hcirc i _
      · exact happ i true _

/-- The linking matrix expands the classes of the surface loops in the presented cobordism. -/
theorem IsLinkingMatrix.classes {L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ}
    (hL : T.IsLinkingMatrix L) {M : Cobordism g f} (h : T.Presents M) (b : ArcIndex g f) :
    M.longitudeClass b = ∑ a, L a b • M.meridianClass a := by
  obtain ⟨J, hJ, -⟩ := h.exists_map
  have hinj : Function.Injective (firstHomologyMap (J : C(M.carrier, T.exterior))) :=
    Function.LeftInverse.injective
      (g := firstHomologyMap (J.symm : C(T.exterior, M.carrier)))
      (firstHomologyMap_leftInverse J.symm_apply_apply)
  refine hinj ?_
  rw [(hJ b).1, hL b, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_zsmul, (hJ a).2]

/-- In a homology cube the classes of the loops standing for meridians are independent. -/
theorem Presents.meridianClass_independent {M : Cobordism g f} (h : T.Presents M)
    (hT : T.toCobordism.IsHomologyCube) (n : ArcIndex g f → ℤ)
    (hn : ∑ a, n a • M.meridianClass a = 0) (b : ArcIndex g f) : n b = 0 := by
  obtain ⟨J, hJ, -⟩ := h.exists_map
  refine T.meridians_independent (subsingleton_of_isHomologyCube hT two_ne_zero) n ?_ b
  have := congrArg (firstHomologyMap (J : C(M.carrier, T.exterior))) hn
  rw [map_sum, map_zero] at this
  rw [← this]
  exact Finset.sum_congr rfl fun a _ => by rw [map_zsmul, (hJ a).2]

/-- **Two tangles in homology cubes which present one cobordism have one linking matrix.** -/
theorem IsLinkingMatrix.eq_of_presents {T' : BottomTopTangle g f}
    {L L' : Matrix (ArcIndex g f) (ArcIndex g f) ℤ} (hL : T.IsLinkingMatrix L)
    (hL' : T'.IsLinkingMatrix L') (hT : T.toCobordism.IsHomologyCube) {M : Cobordism g f}
    (h : T.Presents M) (h' : T'.Presents M) : L = L' := by
  ext a b
  refine sub_eq_zero.1 (h.meridianClass_independent hT (fun c => L c b - L' c b) ?_ a)
  rw [Finset.sum_congr rfl fun c _ => sub_zsmul _ (L c b) (L' c b), Finset.sum_add_distrib,
    Finset.sum_neg_distrib, add_neg_eq_zero]
  exact (hL.classes h b).symm.trans (hL'.classes h' b)

end BottomTopTangle

/-- **A cobordism has at most one linking matrix.** -/
theorem Cobordism.IsLinkingMatrix.unique {g f : ℕ} {M : Cobordism g f}
    {L L' : Matrix (ArcIndex g f) (ArcIndex g f) ℤ} (h : M.IsLinkingMatrix L)
    (h' : M.IsLinkingMatrix L') : L = L' := by
  obtain ⟨T, hT, hTM, hL⟩ := h
  obtain ⟨T', -, hTM', hL'⟩ := h'
  exact hL.eq_of_presents hL' hT hTM hTM'

end FiniteTypeFoundations

end
