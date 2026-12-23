/-
Singular cochains and their derived sections, near the points of a larger space.
-/
import Canon.Lemmas.DeligneWeight.Comparison.Nearby
import Canon.Lemmas.DeligneWeight.SheafForm.CochainFunctor
import Canon.Lemmas.DeligneWeight.SheafForm.Restriction
import Canon.Lemmas.DeligneWeight.Total.Singular
import Canon.Lemmas.FurtherNotions.WeightFiltration.Additivity.Square

/-!
# Singular cochains and their derived sections

Let `j : U → X` be a continuous map.  Over each open set of `X` the singular cochains of its
preimage have the same cohomology as the derived sections of the presheaves of singular cochains.
So near the points of `X` the two complexes are quasi-isomorphic, with their canonical truncations.

## Main definitions

* `FurtherNotions.DeligneWeight.nearFunctor`: the singular cochains of `U`, with conditions near the
  subsets of `X`.
* `FurtherNotions.DeligneWeight.nearToSingular`, `FurtherNotions.DeligneWeight.nearToCochain`: the maps to
  the singular cochains with conditions over the subsets, and to the derived sections.

## Main results

* `FurtherNotions.DeligneWeight.isLocalQuasiIso_nearToSingular`
* `FurtherNotions.DeligneWeight.isLocalQuasiIso_nearToCochain`
-/

open AlgebraicTopology ComparisonTheorems.DeligneWeight CategoryTheory FarTopology.CochainSheaf Opposite
  TopologicalSpace Topology

noncomputable section

namespace FurtherNotions.DeligneWeight

open LocalComplex

section

variable {V : Type} [TopologicalSpace V] {n : ℕ}

/-- A family of singular cochains of one degree. -/
theorem single_of_mem_singularDegree {a : ∀ q, singularCochain V ℚ q}
    (ha : a ∈ singularDegree V ℚ n) : a = Pi.single n (a n) := by
  funext q
  obtain rfl | hq := eq_or_ne q n
  · rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hq, ha q (by exact_mod_cast hq)]

theorem single_mem_singularDegree (a : singularCochain V ℚ n) :
    (Pi.single n a : ∀ q, singularCochain V ℚ q) ∈ singularDegree V ℚ n := fun q hq =>
  Pi.single_eq_of_ne (by rintro rfl; simp at hq) _

theorem singularD_single (a : singularCochain V ℚ n) :
    singularD V ℚ (Pi.single n a) = Pi.single (n + 1) (singularCoboundary ℚ V ℚ n a) := by
  funext q
  rcases q with _ | q
  · rfl
  · rw [singularD_succ]
    obtain rfl | hq := eq_or_ne q n
    · rw [Pi.single_eq_same, Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne hq, Pi.single_eq_of_ne (by omega), map_zero]

end

variable {U X : TopCat.{0}} (W : Opens U)

/-! ### The singular cochains of an open set -/

/-- The inclusion of an open set. -/
abbrev openInclusion : C(W, U) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The singular cochains of an open set. -/
abbrev cochainsOver : FilteredComplex :=
  .ofDegree (singularD W ℚ) (singularDegree W ℚ) singularD_singularD singularD_mem

/-- The germs of the singular cochains of an open set. -/
def germsOver : (cochainsOver W).Hom (sectionsOver W (cochainPresheafD_comp U)) where
  toFun := (AddMonoidHom.single
      (fun b => ∀ q, (godement (cochainPresheaf ℚ U q) (b + 1)).obj (op W)) 0).comp
    (AddMonoidHom.mk' (fun a q => cochainGerms W (a q)) fun _ _ => funext fun q =>
      map_add (cochainGerms W) _ _)
  map_d' a := by
    have h0 {b q : ℕ} {z : (godement (cochainPresheaf ℚ U q) (b + 1)).obj (op W)} (hz : z = 0) :
        columnD (cochainPresheafD ℚ U) W b q z = 0 := hz ▸ map_zero _
    symm
    funext b q
    rcases b with _ | _ | b
    · refine (zero_add _).trans ?_
      cases q with
      | zero => exact (map_zero (cochainGerms W)).symm
      | succ q => exact (cochainGerms_singularCoboundary (a q)).symm
    · refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero 0)
      · have h : (godementCoboundary (cochainPresheaf ℚ U q) 1).app (op W)
            (cochainGerms W (a q)) = 0 :=
          congrArg (fun φ => φ.app (op W) (a q))
            (godementCoboundary_comp (cochainPresheaf ℚ U q) 0)
        exact (congrArg ((-1 : ℚ) ^ q • ·) h).trans (smul_zero _)
      · cases q with
        | zero => rfl
        | succ q => exact h0 rfl
    · refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero 0)
      · exact map_zero (rowD _ _ _ _)
      · cases q with
        | zero => rfl
        | succ q => exact h0 rfl
  map_mem' {n m a} ha := ⟨fun b q h => by
    cases b with
    | zero =>
      exact (congrArg (cochainGerms W) (ha.1 q (by simpa using h))).trans (map_zero _)
    | succ b => rfl, fun hm => by rw [ha.2 hm, map_zero]⟩

theorem germsOver_single {n : ℕ} (c : singularCochain W ℚ n) :
    germsOver W (Pi.single n c : ∀ q, singularCochain W ℚ q) =
      (Pi.single 0 (Pi.single n (cochainGerms W c)) : SectionsOver (cochainPresheaf ℚ U) W) :=
  congrArg (Pi.single 0) (funext fun q => Pi.apply_single
    (fun q (c : singularCochain W ℚ q) =>
      (cochainGerms W c : (godement (cochainPresheaf ℚ U q) 1).obj (op W)))
    (fun _ => map_zero (cochainGerms W)) n c q)

/-- **The singular cochains of an open set** compute the cohomology of the derived sections of the
singular cochains. -/
theorem bijectiveBetween_germsOver [T2Space U] (hU : ∀ V : Opens U, ParacompactSpace V) :
    (germsOver W).BijectiveBetween (-1) 0 := by
  constructor
  · intro n a ha h
    obtain ⟨u, hu, hau⟩ := FilteredComplex.mem_coboundaries.1 h
    replace hau := sub_eq_zero.1 (hau.2 (by omega))
    have hda := ha.2.2 (by omega)
    obtain ⟨n, rfl⟩ | hn := (le_or_gt 0 n).imp_left Int.eq_ofNat_of_zero_le
    · obtain ⟨c, rfl⟩ : ∃ c, a = Pi.single n c := ⟨_, single_of_mem_singularDegree ha.1.1⟩
      have hc : singularCoboundary ℚ W ℚ n c = 0 := by
        have := (singularD_single c).symm.trans hda
        rwa [Pi.single_eq_zero_iff] at this
      have h₁ := mem_singularCoboundaries_of_sectionsD hU hc (u := u)
        (fun b q h => hu.1 b q (by omega)) ((germsOver_single W c).symm.trans hau)
      rcases n with _ | n
      · rw [mem_singularCoboundaries_zero_iff.1 h₁, Pi.single_zero]
        exact zero_mem _
      · obtain ⟨e, rfl⟩ := mem_singularCoboundaries_succ_iff.1 h₁
        refine FilteredComplex.mem_coboundaries.2 ⟨Pi.single n e, ⟨?_, by simp⟩, ?_⟩
        · convert single_mem_singularDegree e
          simp
        · rw [show (cochainsOver W).d (Pi.single n e) = _ from singularD_single e, sub_self]
          exact zero_mem _
    · rw [show a = 0 from funext fun q => ha.1.1 q (by omega)]
      exact zero_mem _
  · intro n v hv
    obtain ⟨n, rfl⟩ | hn := (le_or_gt 0 n).imp_left Int.eq_ofNat_of_zero_le
    · obtain ⟨c, u, hc, hu, rfl⟩ := exists_eq_germs_add_sectionsD hU
        (fun b q h => hv.1.1 b q (by exact_mod_cast h)) (hv.2.2 (by omega))
      refine ⟨Pi.single n c, ⟨⟨single_mem_singularDegree c, by simp⟩, ?_⟩,
        FilteredComplex.mem_coboundaries.2 ⟨u, ⟨fun b q h => hu b q (by omega), by simp⟩, ?_⟩⟩
      · change singularD W ℚ (Pi.single n c) ∈ (cochainsOver W).weight _ _
        rw [singularD_single, hc, Pi.single_zero]
        exact zero_mem _
      · rw [germsOver_single, add_sub_cancel_left]
        exact (sub_self (sectionsD (cochainPresheafD ℚ U) W u)).symm ▸ zero_mem _
    · refine ⟨0, zero_mem _, ?_⟩
      rw [show v = 0 from funext fun b => funext fun q => hv.1.1 b q (by omega), map_zero, sub_zero]
      exact zero_mem _

/-! ### Near the points of a larger space -/

variable (j : U ⟶ X)

/-- The singular cochains of `U`, with conditions near the subsets of `X`. -/
abbrev nearSingular : LocalComplex X := ((singular U ℚ).pushforward j).nearby

variable {j} in
theorem mem_nearSingular {V : Set X} (hV : IsOpen V) {n m : ℤ} {a : ∀ q, singularCochain U ℚ q} :
    a ∈ (nearSingular j).P V n m ↔ a ∈ (singular U ℚ).P (j ⁻¹' V) n m :=
  ⟨fun ⟨_, _, hO, ha⟩ => (singular U ℚ).anti (Set.preimage_mono hO) ha,
    fun ha => ⟨V, hV, subset_rfl, ha⟩⟩

/-- The restriction of the singular cochains to the preimage of an open set. -/
def restrictSingular (V : Opens X) :
    ((nearSingular j).sectionComplex V).Hom (cochainsOver ((Opens.map j).obj V)) where
  toFun := (singularPullBack ℚ (openInclusion ((Opens.map j).obj V))).f
  map_d' := (singularPullBack ℚ _).f_d
  map_mem' {n m a} ha := by
    have h := (mem_nearSingular V.isOpen).1 ha
    exact ⟨(mem_singular.1 ((singularPullBack ℚ _).f_mem h)).1, fun hm => funext fun q => funext
      ((isVanishingOn_iff_comp_singularSimplexMap _).1 ((mem_singular.1 h).2 hm q))⟩

/-- The singular cochains of an open set are the quotient by those that vanish over it. -/
theorem bijectiveBetween_restrictSingular (V : Opens X) :
    (restrictSingular j V).BijectiveBetween (-1) 0 := by
  refine FilteredComplex.Hom.bijectiveBetween_of_surjective (fun n a ha => ?_) fun n a ha h => ?_
  · have h (q : ℕ) : ∃ x, singularCochainMap ℤ ℚ q (openInclusion ((Opens.map j).obj V)) x = a q ∧
        (a q = 0 → x = 0) := by
      by_cases h : a q = 0
      · exact ⟨0, by rw [h, map_zero], fun _ => rfl⟩
      · obtain ⟨x, hx⟩ := WeightFiltration.singularCochainMap_surjective (k := ℤ)
          (f := openInclusion ((Opens.map j).obj V)) Subtype.val_injective q (a q)
        exact ⟨x, hx, fun h' => (h h').elim⟩
    choose x hx hx' using h
    exact ⟨x, (mem_nearSingular V.isOpen).2 (mem_singular.2 ⟨fun q hq => hx' q (ha.1 q hq),
      by simp⟩), funext hx⟩
  · rw [mem_nearSingular V.isOpen, mem_singular] at ha ⊢
    exact ⟨ha.1, fun hm q => (isVanishingOn_iff_comp_singularSimplexMap _).2
      (congrFun (congrFun (h.2 hm) q))⟩

variable (U) in
/-- The germs of the singular cochains of the space. -/
def familyGerms : (∀ q, singularCochain U ℚ q) →+ DerivedSections (cochainPresheaf ℚ U) :=
  (germsOver ⊤).toFun.comp (singularPullBack ℚ (openInclusion ⊤)).f

/-- The germs commute with the restrictions. -/
theorem restrictSections_familyGerms (a : ∀ q, singularCochain U ℚ q) :
    restrictSections W (familyGerms U a) =
      germsOver W ((singularPullBack ℚ (openInclusion W)).f a) := by
  funext b q
  cases b with
  | zero => exact (cochainGerms_cochainRes le_top _).symm
  | succ b => rfl

/-- The germs of the singular cochains, as a map to their derived sections. -/
def nearToDerived : (nearSingular j).Hom
    ((derivedSections (cochainPresheafD ℚ U) (cochainPresheafD_comp U) coarseSteps).pushforward j)
    where
  f := familyGerms U
  f_d a := (congrArg (germsOver ⊤) ((singularPullBack ℚ _).f_d a)).trans
    (((germsOver ⊤).map_d _).trans (sectionsD_top _ _))
  f_mem {V n m a} := fun ⟨O, hO, hV, ha⟩ => by
    have h₀ := (mem_singular.1 ((singularPullBack ℚ (openInclusion (⊤ : Opens U))).f_mem ha)).1
    have h := (restrictSingular j ⟨O, hO⟩).map_mem ((mem_nearSingular hO).2 ha)
    refine LocalComplex.anti _ (Set.preimage_mono hV) ((mem_derivedSections_coarseSteps
      (W := (Opens.map j).obj ⟨O, hO⟩) (cochainPresheafD_comp U)).2
        ⟨((germsOver ⊤).map_mem (m := 0) ⟨h₀, fun h => (h.ne rfl).elim⟩).1, fun hm => ?_⟩)
    exact (restrictSections_familyGerms _ a).trans ((congrArg _ (h.2 hm)).trans (map_zero _))

theorem isLocalQuasiIso_nearToDerived [T2Space U] (hU : ∀ V : Opens U, ParacompactSpace V) :
    (nearToDerived j).IsLocalQuasiIso 0 := by
  refine Hom.isLocalQuasiIso_of_isOpen fun V hV => ?_
  let W := (Opens.map j).obj ⟨V, hV⟩
  let χ : ((nearSingular j).sectionComplex V).Hom (sectionsOver W (cochainPresheafD_comp U)) :=
    { toFun := (germsOver W).toFun.comp (restrictSingular j ⟨V, hV⟩).toFun
      map_d' := fun a => (congrArg _ ((restrictSingular j ⟨V, hV⟩).map_d a)).trans
        ((germsOver W).map_d _)
      map_mem' := fun ha => (germsOver W).map_mem ((restrictSingular j ⟨V, hV⟩).map_mem ha) }
  have h : χ.BijectiveBetween (-1) 0 :=
    (bijectiveBetween_restrictSingular j ⟨V, hV⟩).comp (bijectiveBetween_germsOver W hU)
      fun _ => rfl
  exact (bijectiveBetween_restrictHom W (cochainPresheafD_comp U)).of_comp_left h
    fun a => (restrictSections_familyGerms _ a).symm

/-! ### The functors -/

/-- The **singular cochains** of the source of a continuous map, with conditions near the subsets of
the target. -/
def nearFunctor : MapFunctor.{0} where
  obj j := (nearSingular j.hom).truncate
  map f := (((singularPullBack ℚ f.left.hom).pushforward fun y =>
    (congrArg (fun h => h y) f.w).symm).nearby f.right.hom.continuous).truncate
  map_comp _ _ _ := rfl

/-- The identity of the singular cochains, as a natural transformation. -/
def nearToSingular : nearFunctor.Hom (singularFunctor ℚ) where
  app _ := (nearbyHom _).truncate
  app_map _ _ := rfl

theorem isLocalQuasiIso_nearToSingular (j : Arrow TopCat.{0}) (m : ℤ) :
    (nearToSingular.app j).IsLocalQuasiIso m :=
  (isLocalQuasiIso_nearbyHom _ 0).truncate m

/-- The germs of the singular cochains, as a natural transformation. -/
def nearToCochain : nearFunctor.Hom cochainFunctor where
  app j := (nearToDerived j.hom).truncate
  app_map {_ j} f a := by
    funext b q
    rcases b with _ | b
    · exact (congrArg
        (fun φ => φ.app (op ⊤) (singularCochainMap ℤ ℚ q (openInclusion (⊤ : Opens j.left)) (a q)))
        (godementCoboundary_comp_resolutionPullback (cochainPullback f.left) 0 q)).symm
    · exact (map_zero (pullSection (cochainPullback f.left) (b + 2) q)).symm

/-- **Singular cochains and their derived sections** are quasi-isomorphic near the points of the
target. -/
theorem isLocalQuasiIso_nearToCochain (j : Arrow TopCat.{0}) [T2Space j.left]
    (hj : ∀ V : Opens j.left, ParacompactSpace V) (m : ℤ) :
    (nearToCochain.app j).IsLocalQuasiIso m :=
  (isLocalQuasiIso_nearToDerived j.hom hj).truncate m

end FurtherNotions.DeligneWeight

end
