import Canon.DefectTQFT.AGS.MappingClassAction
import Canon.Lemmas.DefectTQFT.AGS.StandardClasses
import Canon.Lemmas.FurtherTheory.AGS.MarkedAction
import Canon.Lemmas.GroupTheory.FreeGroup.RankTwoInner
import Canon.Lemmas.StableMappingClass.Closing.Bridge.DiscModel
import Canon.Lemmas.StableMappingClass.Closing.Proofs.RelatorCentraliser
import Canon.Lemmas.StableMappingClass.Holed.Proofs.OneHole

/-!
# The kernel of filling in the disc of the cilium

An element of the mapping class group of the surface without the disc that is trivial on the
fundamental group of the surface with the disc filled in is a power of the twist about the rim: the
conjugation by a power of the element around the cilium.

## Main results

* `DefectTQFT.AGS.exists_eq_conj_zpow_of_mem_boundaryMod`
-/

open Surface Surface.Johnson StableMappingClass StableMappingClass.Closing

namespace StableMappingClass.Closing

variable {g p : ℕ}

/-- Automorphisms fixing the relator that are trivial modulo it are conjugations by its powers, in
every genus. -/
theorem twistKernel_of_genus (g : ℕ) : TwistKernel g := by
  rcases lt_or_ge 1 g with hg | hg
  · exact twistKernel hg
  intro θ hθ hmod
  interval_cases g
  · exact ⟨0, MulEquiv.ext fun x => Subsingleton.elim _ _⟩
  let e : FreeGroup (Fin 1 ⊕ Fin 1) ≃* FreeGroup (Fin 2) :=
    FreeGroup.freeGroupCongr finSumFinEquiv
  let α : FreeGroup (Fin 1 ⊕ Fin 1) →* Multiplicative (Fin 2 → ℤ) :=
    Knot.GenusOneFibred.abelianMap.comp e.toMonoidHom
  have hker : Subgroup.normalClosure {surfaceRelator 1} ≤ α.ker :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 (by
      simp [surfaceRelator, MonoidHom.mem_ker]))
  obtain ⟨c, hc⟩ := FreeGroup.exists_eq_conj_of_abelianMap_eq (e.symm.trans (θ.trans e))
    fun x => by
      have := hker (hmod (e.symm x))
      rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at this
      simpa [α] using this
  have hθc : ∀ y, θ y = e.symm c * y * (e.symm c)⁻¹ := fun y => by
    have := congrArg e.symm (hc (e y))
    simpa using this
  have hR : θ (surfaceRelator 1) = surfaceRelator 1 := hθ
  obtain ⟨n, hn⟩ := exists_zpow_eq_of_commute_surfaceRelator one_ne_zero
    (u := e.symm c) (by
      rw [hθc, mul_inv_eq_iff_eq_mul] at hR
      exact hR)
  exact ⟨n, MulEquiv.ext fun y => by rw [hθc, hn, MulAut.conj_apply]⟩

/-- Every circle but one generates its centraliser, if some homomorphism to the integers takes the
value `1` on it. -/
theorem exists_zpow_eq_of_commute_of_map {G : Type*} [Group G] [IsFreeGroup G] {c u : G}
    (f : G →* Multiplicative ℤ) (hf : f c = Multiplicative.ofAdd 1) (h : Commute u c) :
    ∃ n : ℤ, u = c ^ n := by
  obtain ⟨z, hu, hR⟩ := Canon.inCyclic_of_commute_of_isFreeGroup h
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hu
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hR
  have hm : m * (f z).toAdd = 1 := by
    have := congrArg Multiplicative.toAdd hf
    rwa [map_zpow, toAdd_zpow, toAdd_ofAdd, smul_eq_mul] at this
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ hm) with rfl | rfl
  · exact ⟨k, by rw [zpow_one]⟩
  · exact ⟨-k, by rw [← zpow_mul]; ring_nf⟩

/-- The number of turns about the hole `i`, against those about the last one. -/
def turnHom (g p : ℕ) (i : Fin p) : holedGroup g p →* Multiplicative ℤ :=
  FreeGroup.lift (Sum.elim (fun _ => 1) fun j => if i = j then Multiplicative.ofAdd 1 else 1)

theorem turnHom_circle_castSucc (i j : Fin p) : turnHom g p i (circle g p j.castSucc) =
    if i = j then Multiplicative.ofAdd 1 else 1 := by
  simp [turnHom]

theorem turnHom_circle_last (i : Fin p) :
    turnHom g p i (circle g p (Fin.last p)) = Multiplicative.ofAdd (-1) := by
  have h := map_relation (turnHom g p i)
  have h1 : FreeGroup.lift (fun s => turnHom g p i (FreeGroup.of (Sum.inl s)))
      (surfaceRelator g) = 1 := by
    rw [surfaceRelator, map_list_prod, List.map_ofFn]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    simp
  rw [h1, one_mul, List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
    List.prod_ofFn] at h
  simp only [turnHom_circle_castSucc, Finset.prod_ite_eq, Finset.mem_univ, if_true] at h
  simpa using eq_inv_of_mul_eq_one_right h

/-- **Only its powers commute with the loop of a hole.** -/
theorem exists_zpow_eq_of_commute_circle (j : Fin (p + 1)) {u : holedGroup g p}
    (h : Commute u (circle g p j)) : ∃ n : ℤ, u = circle g p j ^ n := by
  induction j using Fin.lastCases with
  | cast j =>
    exact exists_zpow_eq_of_commute_of_map (turnHom g p j)
      (by rw [turnHom_circle_castSucc, if_pos rfl]) h
  | last =>
    rcases p with - | p
    · obtain rfl | hg := eq_or_ne g 0
      · exact ⟨0, Subsingleton.elim _ _⟩
      rw [show Fin.last 0 = 0 from rfl, circle_zero] at h ⊢
      obtain ⟨v, rfl⟩ := (handleEquiv g).surjective u
      obtain ⟨n, rfl⟩ := exists_zpow_eq_of_commute_surfaceRelator hg (u := v)
        ((handleEquiv g).injective (by simpa using h.inv_right.eq))
      exact ⟨-n, by simp⟩
    · obtain ⟨n, hn⟩ := exists_zpow_eq_of_commute_of_map (turnHom g (p + 1) 0)
        (by rw [map_inv, turnHom_circle_last]; rfl) h.inv_right
      exact ⟨-n, by rw [hn]; simp⟩

/-- Filling the last hole keeps the other loops. -/
theorem holedMap_skip_circle_castSucc (j : Fin (p + 1)) :
    holedMap g (skipMap p (Fin.last (p + 1))) (circle g (p + 1) j.castSucc) = circle g p j := by
  have hf : fibre (skipMap p (Fin.last (p + 1))) j.castSucc = [j] :=
    (pairwise_fibre _ _).eq_of_mem_iff (List.pairwise_singleton _ _) fun x => by
      rw [mem_fibre, List.mem_singleton, show skipMap p (Fin.last (p + 1)) x = x.castSucc from
        Fin.succAbove_last_apply x, Fin.castSucc_inj]
  rw [holedMap_circle, fibreProd, hf]
  simp

/-- Filling the last hole makes its loop trivial. -/
theorem holedMap_skip_circle_last :
    holedMap g (skipMap p (Fin.last (p + 1))) (circle g (p + 1) (Fin.last (p + 1))) = 1 := by
  rw [holedMap_circle, fibreProd]
  refine List.prod_eq_one fun z hz => ?_
  obtain ⟨x, hx, -⟩ := List.mem_map.1 hz
  rw [mem_fibre, show skipMap p (Fin.last (p + 1)) x = x.castSucc from
    Fin.succAbove_last_apply x] at hx
  exact absurd hx (Fin.castSucc_lt_last x).ne

/-- Loops of different holes are not conjugate. -/
theorem eq_of_isConj_circle {i j : Fin (p + 1)} (h : IsConj (circle g p i) (circle g p j)) :
    i = j := by
  have key : ∀ (k : Fin p) {i j : Fin (p + 1)}, IsConj (circle g p i) (circle g p j) →
      turnHom g p k (circle g p i) = turnHom g p k (circle g p j) := fun k i j h =>
    isConj_iff_eq.1 ((turnHom g p k).map_isConj h)
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rfl
    | cast j =>
      have := key j h
      rw [turnHom_circle_castSucc, turnHom_circle_last, if_pos rfl] at this
      exact absurd this (by decide)
  | cast i =>
    have := key i h
    rw [turnHom_circle_castSucc, if_pos rfl] at this
    induction j using Fin.lastCases with
    | last =>
      rw [turnHom_circle_last] at this
      exact absurd this (by decide)
    | cast j =>
      rw [turnHom_circle_castSucc] at this
      split_ifs at this with hij
      · rw [hij]
      · exact absurd this (by decide)

/-- **The kernel of filling the last hole**: an automorphism that permutes the loops of the other
holes up to conjugation, fixes the loop of the last one and is trivial modulo this loop is the
conjugation by a power of it. -/
theorem exists_eq_conj_circle_zpow {κ : MulAut (holedGroup g p)}
    (hlast : κ (circle g p (Fin.last p)) = circle g p (Fin.last p)) (σ : Fin p → Fin p)
    (hσ : ∀ j, IsConj (κ (circle g p j.castSucc)) (circle g p (σ j).castSucc))
    (hmod : ∀ y, κ y * y⁻¹ ∈ Subgroup.normalClosure {circle g p (Fin.last p)}) :
    ∃ n : ℤ, κ = MulAut.conj (circle g p (Fin.last p) ^ n) := by
  rcases p with - | p
  · have hR : circle g 0 (Fin.last 0) = (handleEquiv g (surfaceRelator g))⁻¹ := circle_zero
    rw [hR] at hlast hmod ⊢
    obtain ⟨n, hn⟩ := twistKernel_of_genus g (MulAut.congr (handleEquiv g).symm κ)
      ((handleEquiv g).injective (by simpa [MulAut.congr_apply] using hlast)) fun x => by
        have hle : Subgroup.normalClosure {(handleEquiv g (surfaceRelator g))⁻¹} ≤
            (Subgroup.normalClosure {surfaceRelator g}).comap (handleEquiv g).symm.toMonoidHom :=
          Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 (by
            simpa [-handleEquiv_apply] using
              Subgroup.subset_normalClosure (Set.mem_singleton (surfaceRelator g))))
        simpa [MulAut.congr_apply, -handleEquiv_apply] using hle (hmod (handleEquiv g x))
    refine ⟨-n, MulEquiv.ext fun y => ?_⟩
    obtain ⟨x, rfl⟩ := (handleEquiv g).surjective y
    have h := congrArg (handleEquiv g) (DFunLike.congr_fun hn x)
    rw [MulAut.conj_apply, map_mul, map_mul, map_inv, map_zpow] at h
    rw [MulAut.conj_apply, inv_zpow', neg_neg]
    simpa [MulAut.congr_apply, -handleEquiv_apply] using h
  set last := Fin.last (p + 1)
  set kill := holedMap g (skipMap p last)
  have hker : Subgroup.normalClosure {circle g (p + 1) last} ≤ kill.ker :=
    Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 holedMap_skip_circle_last)
  have hkill : ∀ y, kill (κ y) = kill y := fun y => by
    have := hker (hmod y)
    rwa [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at this
  have hex : ∀ j : Fin (p + 1), ∃ u, kill u = 1 ∧
      κ (circle g (p + 1) j.castSucc) = u⁻¹ * circle g (p + 1) j.castSucc * u := fun j => by
    have hj := kill.map_isConj (hσ j)
    rw [hkill, holedMap_skip_circle_castSucc, holedMap_skip_circle_castSucc] at hj
    obtain ⟨c, hc⟩ := isConj_iff.1 (hσ j)
    rw [← eq_of_isConj_circle hj] at hc
    obtain ⟨n, hn⟩ := exists_zpow_eq_of_commute_circle j (u := kill c) (by
      have := congrArg kill hc
      rwa [map_mul, map_mul, map_inv, hkill, holedMap_skip_circle_castSucc,
        mul_inv_eq_iff_eq_mul] at this)
    refine ⟨circle g (p + 1) j.castSucc ^ (-n) * c, ?_, ?_⟩
    · rw [map_mul, map_zpow, holedMap_skip_circle_castSucc, hn, ← zpow_add, neg_add_cancel,
        zpow_zero]
    · rw [eq_inv_mul_of_mul_eq (mul_inv_eq_iff_eq_mul.1 hc)]
      group
  choose u hu hκ using hex
  let s : framedAut g (p + 1) := ⟨⟨Fin.lastCases 1 u, κ⟩, fun j => by
    induction j using Fin.lastCases with
    | last => simpa [last] using hlast
    | cast j => simpa using hκ j⟩
  have hs : framedMap g (skipMap p last) s = 1 := framedAut_ext (fun i => by
      rw [framedMap_left, show skipMap p last i = i.castSucc from Fin.succAbove_last_apply i]
      simp only [s, Fin.lastCases_castSucc]
      exact hu i) fun x => by
    rw [framedMap_right, transportEnd, liftHom_handle]
    exact (hkill _).trans (holedMap_handle _ x)
  obtain ⟨n, hn⟩ := exists_eq_holeTwist_zpow (twistKernel_of_genus _) hs (by simp [s])
  rw [← QuotientGroup.mk_zpow, QuotientGroup.eq] at hn
  obtain ⟨z, hz⟩ := hn
  have hst : holeTwist g (p + 1) last ^ n = s * innerPair g (p + 1) z := by
    rw [hz, mul_inv_cancel_left]
  have hright : ∀ y, κ (z * y * z⁻¹) = y := fun y => by
    have h := congrArg (fun t : framedAut g (p + 1) => t.1.right y) hst
    simp only [SubgroupClass.coe_zpow, holeTwist_zpow, MulAut.one_apply, Subgroup.coe_mul,
      SemidirectProduct.mul_right, MulAut.mul_apply, innerPair_right] at h
    exact h.symm
  have hleft : κ z⁻¹ = circle g (p + 1) last ^ n := by
    have h := congrArg (fun t : framedAut g (p + 1) => t.1.left last) hst
    simp only [SubgroupClass.coe_zpow, holeTwist_zpow, Pi.mulSingle_eq_same, Subgroup.coe_mul,
      SemidirectProduct.mul_left, Pi.mul_apply, tupleAut_apply, innerPair_left] at h
    rw [h]
    simp [s, last]
  refine ⟨n, MulEquiv.ext fun y => ?_⟩
  have h := hright y
  rw [map_mul, map_mul, hleft, ← inv_inv (κ z), ← map_inv, hleft] at h
  rw [MulAut.conj_apply]
  conv_rhs => rw [← h]
  group

end StableMappingClass.Closing

namespace DefectTQFT.AGS

open StableMappingClass.Closing (handleHom)

variable {g m : ℕ}

/-- The homomorphism to the free group on the loops of the standard graph that takes the handles to
the commutator basis and the loops of the holes to those of the punctures. -/
def holesToLoops (g m : ℕ) : holedGroup g m →* FreeGroup (Fin (2 * g + m)) :=
  FreeGroup.lift (Sum.elim
    (fun s => FreeGroup.map (Fin.castAdd m) (commutatorBasis g (FreeGroup.of s)))
    fun j => FreeGroup.of (Fin.natAdd (2 * g) j))

/-- The homomorphism the other way. -/
def loopsToHoles (g m : ℕ) : FreeGroup (Fin (2 * g + m)) →* holedGroup g m :=
  FreeGroup.lift (Fin.addCases
    (fun i => if (i : ℕ) % 2 = 0 then FreeGroup.of (Sum.inl (Sum.inl ⟨i / 2, by omega⟩)) else
      (FreeGroup.of (Sum.inl (Sum.inr ⟨i / 2, by omega⟩)))⁻¹)
    fun j => FreeGroup.of (Sum.inr j))

theorem loopsToHoles_handle (i : Fin g) :
    loopsToHoles g m (FreeGroup.of (Fin.castAdd m (indexA i))) = FreeGroup.of (.inl (.inl i)) ∧
      loopsToHoles g m (FreeGroup.of (Fin.castAdd m (indexB i))) =
        (FreeGroup.of (.inl (.inr i)))⁻¹ := by
  constructor <;> rw [loopsToHoles, FreeGroup.lift_apply_of, Fin.addCases_left]
  · simp
  · simp [Nat.add_mod, show (2 * (i : ℕ) + 1) / 2 = i by omega]

theorem holesToLoops_handle (i : Fin g) :
    holesToLoops g m (FreeGroup.of (.inl (.inl i))) = FreeGroup.of (Fin.castAdd m (indexA i)) ∧
      holesToLoops g m (FreeGroup.of (.inl (.inr i))) =
        (FreeGroup.of (Fin.castAdd m (indexB i)))⁻¹ := by
  simp [holesToLoops, commutatorBasis]

/-- The free group on the loops of the standard graph is the group of the surface with holes. -/
def holesEquiv (g m : ℕ) : holedGroup g m ≃* FreeGroup (Fin (2 * g + m)) :=
  (holesToLoops g m).toMulEquiv (loopsToHoles g m)
    (FreeGroup.ext_hom _ _ fun x => by
      rcases x with (i | i) | j
      · rw [MonoidHom.comp_apply, (holesToLoops_handle i).1, (loopsToHoles_handle i).1]; rfl
      · rw [MonoidHom.comp_apply, (holesToLoops_handle i).2, map_inv, (loopsToHoles_handle i).2,
          inv_inv]; rfl
      · simp [holesToLoops, loopsToHoles])
    (FreeGroup.ext_hom _ _ fun x => by
      induction x using Fin.addCases with
      | left i =>
        rcases exists_indexA_or_indexB i with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · rw [MonoidHom.comp_apply, (loopsToHoles_handle i).1, (holesToLoops_handle i).1]; rfl
        · rw [MonoidHom.comp_apply, (loopsToHoles_handle i).2, map_inv, (holesToLoops_handle i).2,
            inv_inv]; rfl
      | right j => simp [holesToLoops, loopsToHoles])

theorem holesEquiv_circle_castSucc (j : Fin m) :
    holesEquiv g m (circle g m j.castSucc) = FreeGroup.of (Fin.natAdd (2 * g) j) := by
  rw [circle_castSucc]
  simp [holesEquiv, holesToLoops]

theorem holesEquiv_circle_last :
    holesEquiv g m (circle g m (Fin.last m)) = (markedBoundaryWord g m)⁻¹ := by
  have h : ∀ v, holesToLoops g m (StableMappingClass.Closing.handleHom g m v) =
      FreeGroup.map (Fin.castAdd m) (commutatorBasis g v) := DFunLike.congr_fun (show
    (holesToLoops g m).comp (StableMappingClass.Closing.handleHom g m) =
      (FreeGroup.map (Fin.castAdd m)).comp (commutatorBasis g) from
        FreeGroup.ext_hom _ _ fun s => by simp [holesToLoops, StableMappingClass.Closing.handleHom])
  rw [FurtherTheory.AGS.eq_partialBoundary (R := markedBoundaryWord g) rfl (fun _ => rfl) m,
    FurtherTheory.AGS.partialBoundary_last, circle, Fin.lastCases_last, map_inv, map_mul,
    map_list_prod, List.map_ofFn]
  refine congrArg (·⁻¹) (congrArg₂ (· * ·) ?_ (congrArg List.prod (congrArg List.ofFn
    (funext fun j => ?_))))
  · rw [← commutatorBasis_surfaceRelator]
    exact h _
  · simp [holesEquiv, holesToLoops]

/-- **The kernel of filling in the disc**: an element of the mapping class group without the disc
that is trivial modulo the element around the cilium is the conjugation by a power of it. -/
theorem exists_eq_conj_zpow_of_mem_boundaryMod {κ : MulAut (FreeGroup (Fin (2 * g + m)))}
    (hκ : κ ∈ boundaryMod g m)
    (hmod : ∀ a, κ a * a⁻¹ ∈ Subgroup.normalClosure {markedBoundaryWord g m}) :
    ∃ n : ℤ, κ = MulAut.conj (markedBoundaryWord g m ^ n) := by
  obtain ⟨hw, σ, hσ⟩ := hκ
  set E := holesEquiv g m
  have hE : ∀ y, MulAut.congr E.symm κ y = E.symm (κ (E y)) := fun _ => rfl
  obtain ⟨n, hn⟩ := exists_eq_conj_circle_zpow (κ := MulAut.congr E.symm κ)
    (by rw [hE, holesEquiv_circle_last, map_inv κ, hw, ← holesEquiv_circle_last,
      MulEquiv.symm_apply_apply]) σ
    (fun j => by
      have := E.symm.toMonoidHom.map_isConj (hσ j)
      rw [← holesEquiv_circle_castSucc, ← holesEquiv_circle_castSucc] at this
      simpa [E] using this)
    fun y => by
      have hle : Subgroup.normalClosure {markedBoundaryWord g m} ≤
          (Subgroup.normalClosure {circle g m (Fin.last m)}).comap E.symm.toMonoidHom :=
        Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 (by
          rw [SetLike.mem_coe, Subgroup.mem_comap, ← inv_inv (markedBoundaryWord g m),
            ← holesEquiv_circle_last, map_inv, inv_mem_iff]
          simpa [E] using Subgroup.subset_normalClosure (Set.mem_singleton _)))
      simpa [hE] using hle (hmod (E y))
  refine ⟨-n, MulEquiv.ext fun a => ?_⟩
  have h := congrArg E (DFunLike.congr_fun hn (E.symm a))
  rw [hE, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, MulAut.conj_apply, map_mul, map_mul,
    map_inv, map_zpow, holesEquiv_circle_last, MulEquiv.apply_symm_apply, inv_zpow'] at h
  rw [h, MulAut.conj_apply]

end DefectTQFT.AGS
