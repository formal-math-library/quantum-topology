/-
The push-forward of a constructible factorization algebra along the collapse of an interval.
-/
import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Decomposition.Glue
import Canon.Lemmas.Checks.PointedMorita.Proofs.Pushforward
import Canon.Lemmas.Checks.PointedMorita.Proofs.WideIntervals
import Canon.Lemmas.Topology.Conical.Components

/-!
# The collapse of the interval between two marked points

The map `FactorizationHomology.collapse` of the line to itself, which collapses the interval
`[0, 1]` to a point, takes two marked points to one. The push-forward along it of a factorization
algebra that is constructible for the marked points `0` and `1` is constructible for the marked
point `0`.

## Main results

* `FactorizationHomology.IsConstructibleFactorizationAlgebra.pushforward_collapse`
-/

open CategoryTheory SSet Simplicial Opposite TopologicalSpace Topology InfinityCat
open Checks.FactorizationUnions (isCoCartesianEdge_app_of_unions)

noncomputable section

namespace FactorizationHomology

theorem collapse_of_nonpos {t : ℝ} (h : t ≤ 0) : collapse t = t := by
  change min t 0 + max (t - 1) 0 = t
  rw [min_eq_left h, max_eq_right (by linarith), add_zero]

theorem collapse_of_one_le {t : ℝ} (h : 1 ≤ t) : collapse t = t - 1 := by
  change min t 0 + max (t - 1) 0 = t - 1
  rw [min_eq_right (by linarith), max_eq_left (by linarith), zero_add]

theorem monotone_collapse : Monotone collapse := fun s t h => by
  change min s 0 + max (s - 1) 0 ≤ min t 0 + max (t - 1) 0
  exact add_le_add (min_le_min_right _ h) (max_le_max_right _ (sub_le_sub_right h 1))

theorem surjective_collapse : Function.Surjective collapse := fun t => by
  rcases le_total t 0 with h | h
  · exact ⟨t, collapse_of_nonpos h⟩
  · exact ⟨t + 1, (collapse_of_one_le (by linarith)).trans (by ring)⟩

/-- A basic neighbourhood in the line is an interval. -/
theorem ordConnected_of_isStratifiedBasicNbhd {m : ℕ} {s : ℝ → ℕ} {U : Opens ℝ} {x : ℝ}
    (h : IsStratifiedBasicNbhd m s U x) : (U : Set ℝ).OrdConnected := by
  obtain ⟨-, L, _, -, -, e, -⟩ := h
  have := isPreconnected_range (continuous_subtype_val.comp e.symm.continuous)
  rw [e.symm.surjective.range_comp, Subtype.range_coe] at this
  exact this.ordConnected

/-- A basic neighbourhood meets no stratum below the one of its centre. -/
theorem le_of_isStratifiedBasicNbhd {m : ℕ} {s : ℝ → ℕ} {U : Opens ℝ} {x y : ℝ}
    (h : IsStratifiedBasicNbhd m s U x) (hy : y ∈ U) : s x ≤ s y := by
  obtain ⟨-, L, _, -, sL, e, -, hs, -⟩ := h
  rw [hs ⟨y, hy⟩]
  rcases OpenCone.eq_apex_or_eq_mk (e ⟨y, hy⟩).2 with h | ⟨t, l, ht, h⟩
  · rw [h]
    exact le_rfl
  · rw [h, show coneLevel (s x) sL (OpenCone.mk t l) = s x + 1 + sL l from if_neg ht.ne']
    omega

variable {C : SymmetricMonoidalInfinityCategory.{0}} {A : nerve (OpenFam ℝ) ⟶ C.total}

/-- An open interval around a single marked point is a basic neighbourhood of it. -/
theorem isStratifiedBasicNbhd_pairStrata {U : Opens ℝ} (hU : (U : Set ℝ).OrdConnected) {x : ℝ}
    (hx : x ∈ U) (h₀ : x = 0 ∨ x = 1) (h₁ : ∀ y ∈ U, y = 0 ∨ y = 1 → y = x) :
    IsStratifiedBasicNbhd 2 pairStrata U x :=
  (nonempty_homeomorph_real_of_ordConnected U.isOpen hU ⟨x, hx⟩).elim fun e =>
    isStratifiedBasicNbhd_of_eq_zero e hx (if_pos h₀) fun y hy h => if_neg fun h' => h (h₁ y hy h')

/-- An open interval around the marked points `0` and `1`, without the cuts `x i` between them for
`i` in `K`, is the disjoint union of three pieces: below the first cut, between the cuts, and above
the last one. -/
def cutPieces (x : ℕ → ℝ) (K : CutSet) (U : Opens ℝ) : OpenFam ℝ :=
  ⟨3, ![U ⊓ ⟨Set.Iio (x (K.1.min' K.2)), isOpen_Iio⟩,
    cutOpen ⟨Set.Ioo (x (K.1.min' K.2)) (x (K.1.max' K.2)), isOpen_Ioo⟩ x K,
    U ⊓ ⟨Set.Ioi (x (K.1.max' K.2)), isOpen_Ioi⟩]⟩

/-- The pieces lie in the interval without the cuts and are disjoint. -/
theorem isHom_cutPieces {x : ℕ → ℝ} (hx : StrictMono x) (h₀ : ∀ i, 0 < x i) (h₁ : ∀ i, x i < 1)
    (K : CutSet) {U : Opens ℝ} (hU : (U : Set ℝ).OrdConnected) (hU₀ : 0 ∈ U) (hU₁ : 1 ∈ U) :
    OpenFam.IsHom (cutPieces x K U) (OpenFam.single.obj (cutOpen U x K))
      fun _ => some (0 : Fin 1) := by
  have hK : x (K.1.min' K.2) ≤ x (K.1.max' K.2) := hx.monotone (K.1.min'_le_max' K.2)
  refine ⟨fun a _ _ => ?_, fun a a' _ _ _ hne => Set.disjoint_left.2 fun y hy hy' => ?_⟩
  · change Fin 3 at a
    fin_cases a
    · rintro y ⟨hy, hy'⟩
      refine ⟨hy, ?_⟩
      rintro ⟨i, hi, rfl⟩
      exact (hx.monotone (K.1.min'_le i hi)).not_gt hy'
    · rintro y ⟨hy, hy'⟩
      exact ⟨hU.out hU₀ hU₁ ⟨((h₀ _).trans hy.1).le, (hy.2.trans (h₁ _)).le⟩, hy'⟩
    · rintro y ⟨hy, hy'⟩
      refine ⟨hy, ?_⟩
      rintro ⟨i, hi, rfl⟩
      exact (hx.monotone (K.1.le_max' i hi)).not_gt hy'
  · change Fin 3 at a a'
    fin_cases a <;> fin_cases a' <;> try exact absurd rfl hne
    · exact lt_asymm hy.2 hy'.1.1
    · exact (hK.trans_lt hy'.2).not_gt hy.2
    · exact lt_asymm hy'.2 hy.1.1
    · exact lt_asymm hy.1.2 hy'.2
    · exact (hK.trans_lt hy.2).not_gt hy'.2
    · exact lt_asymm hy'.1.2 hy.2

/-- The value at an open interval around both marked points does not depend on the interval, which
may be unbounded. -/
theorem isInvertibleEdge_of_ordConnected (hA : IsConstructibleFactorizationAlgebra 2 pairStrata C A)
    {U W : Opens ℝ} (h : U ≤ W) (hU : (U : Set ℝ).OrdConnected) (hW : (W : Set ℝ).OrdConnected)
    (h₀ : 0 ∈ U) (h₁ : 1 ∈ U) :
    IsInvertibleEdge
      (Edge.mk' (A.app _ (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE h))))) := by
  obtain ⟨x, hx⟩ := LineRow.exists_isCut
  have hx := hx (-1) 2 (by norm_num) (by norm_num)
  refine isInvertibleEdge_of_cutOpen hA h hx.strictMono.injective fun K => ?_
  have hA' : IsFactorizationAlgebra C A := ⟨hA.2.1, hA.2.2.1, hA.2.2.2.1⟩
  let u {P : Opens ℝ} (hP : (P : Set ℝ).OrdConnected) (hP₀ : 0 ∈ P) (hP₁ : 1 ∈ P) :
      cutPieces x K P ⟶ OpenFam.single.obj (cutOpen P x K) :=
    ⟨fun _ => some (0 : Fin 1), isHom_cutPieces hx.strictMono hx.pos hx.lt_one K hP hP₀ hP₁⟩
  have hu {P : Opens ℝ} (hP : (P : Set ℝ).OrdConnected) (hP₀ : 0 ∈ P) (hP₁ : 1 ∈ P) :
      IsCoCartesianEdge C.proj (A.app _ (ComposableArrows.mk₁ (u hP hP₀ hP₁))) :=
    isCoCartesianEdge_app_of_unions hA' _ fun b y hy => by
      rcases lt_trichotomy y (x (K.1.min' K.2)) with hm | hm | hm
      · exact ⟨(0 : Fin 3), congrArg some (Subsingleton.elim (α := Fin 1) _ _), hy.1, hm⟩
      · exact absurd ⟨_, K.1.min'_mem K.2, hm.symm⟩ hy.2
      · rcases lt_trichotomy y (x (K.1.max' K.2)) with hM | hM | hM
        · exact ⟨(1 : Fin 3), congrArg some (Subsingleton.elim (α := Fin 1) _ _), ⟨hm, hM⟩, hy.2⟩
        · exact absurd ⟨_, K.1.max'_mem K.2, hM.symm⟩ hy.2
        · exact ⟨(2 : Fin 3), congrArg some (Subsingleton.elim (α := Fin 1) _ _), hy.1, hM⟩
  let f : cutPieces x K U ⟶ cutPieces x K W := ⟨some, fun a b hab => by
      obtain rfl : a = b := Option.some_injective _ hab
      change Fin 3 at a
      fin_cases a
      · exact inf_le_inf_right _ h
      · exact le_rfl
      · exact inf_le_inf_right _ h, fun a a' b hb hb' hne =>
    absurd (Option.some_injective _ (hb.trans hb'.symm)) hne⟩
  refine isInvertibleEdge_of_square (f := f) (u := u hU h₀ h₁) (v := u hW (h h₀) (h h₁)) hA.2.1.1
    rfl (isInvertibleEdge_app_of_members hA.2.1 f (Equiv.refl _) (fun _ => rfl) fun a => ?_)
      (hu hU h₀ h₁) (hu hW (h h₀) (h h₁))
  have b₀ {P : Opens ℝ} (hP : (P : Set ℝ).OrdConnected) (hP₀ : 0 ∈ P) : IsStratifiedBasicNbhd 2
      pairStrata (P ⊓ ⟨Set.Iio (x (K.1.min' K.2)), isOpen_Iio⟩) 0 :=
    isStratifiedBasicNbhd_pairStrata (hP.inter Set.ordConnected_Iio) ⟨hP₀, hx.pos _⟩ (.inl rfl)
      fun y hy h => h.resolve_right fun h => (hx.lt_one _).not_gt (h ▸ hy.2)
  have b₁ {P : Opens ℝ} (hP : (P : Set ℝ).OrdConnected) (hP₁ : 1 ∈ P) : IsStratifiedBasicNbhd 2
      pairStrata (P ⊓ ⟨Set.Ioi (x (K.1.max' K.2)), isOpen_Ioi⟩) 1 :=
    isStratifiedBasicNbhd_pairStrata (hP.inter Set.ordConnected_Ioi) ⟨hP₁, hx.lt_one _⟩ (.inr rfl)
      fun y hy h => h.resolve_left fun h => (hx.pos _).not_gt (h ▸ hy.2)
  change Fin 3 at a
  fin_cases a
  · exact hA.2.2.2.2 0 0 _ _ _ rfl (b₀ hU h₀) (b₀ hW (h h₀))
  · exact isInvertibleEdge_of_edge_eq (f := (Edge.id (ComposableArrows.mk₀ (OpenFam.single.obj
      (cutOpen ⟨Set.Ioo (x (K.1.min' K.2)) (x (K.1.max' K.2)), isOpen_Ioo⟩ x K)))).map A)
      (congrArg (A.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl rfl))
        ((isInvertibleEdge_id _).map A)
  · exact hA.2.2.2.2 1 1 _ _ _ rfl (b₁ hU h₁) (b₁ hW (h h₁))

/-- The preimage of a basic neighbourhood of an unmarked point is one of each point over it. -/
theorem isStratifiedBasicNbhd_comap_collapse {U : Opens ℝ} {x : ℝ} (hx : collapse x ≠ 0)
    (hU : IsStratifiedBasicNbhd 2 originStrata U (collapse x)) :
    IsStratifiedBasicNbhd 2 pairStrata (Opens.comap collapse U) x ∧ pairStrata x = 1 := by
  have h₁ : ∀ y ∈ Opens.comap collapse U, pairStrata y = 1 := fun y hy => if_neg fun h => by
    have hy₀ : collapse y = 0 := by
      rcases h with rfl | rfl
      · exact collapse_of_nonpos le_rfl
      · exact (collapse_of_one_le le_rfl).trans (sub_self _)
    have := le_of_isStratifiedBasicNbhd hU hy
    rw [hy₀, show originStrata 0 = 0 from if_pos rfl,
      show originStrata (collapse x) = 1 from if_neg hx] at this
    exact absurd this (by decide)
  have hxU : x ∈ Opens.comap collapse U := hU.1
  exact ⟨(nonempty_homeomorph_real_of_ordConnected (Opens.comap collapse U).isOpen
    ((ordConnected_of_isStratifiedBasicNbhd hU).preimage_mono monotone_collapse) ⟨x, hxU⟩).elim
      fun e => isStratifiedBasicNbhd_of_eq_one e hxU h₁, h₁ x hxU⟩

/-- **The push-forward along the collapse of the interval between two marked points** of a
constructible factorization algebra is constructible for the one marked point that remains. -/
theorem IsConstructibleFactorizationAlgebra.pushforward_collapse
    (hA : IsConstructibleFactorizationAlgebra 2 pairStrata C A) :
    IsConstructibleFactorizationAlgebra 2 originStrata C
      (nerveMap (OpenFam.preimage collapse) ≫ A) := by
  have hB := IsFactorizationAlgebra.pushforward (A := A) ⟨hA.2.1, hA.2.2.1, hA.2.2.2.1⟩ collapse
  have h₀ {x : ℝ} : originStrata x = 0 ↔ x = 0 :=
    ⟨fun h => by_contra fun hx => absurd ((if_neg hx).symm.trans h) one_ne_zero, fun h => if_pos h⟩
  refine ⟨isFilteredStratification_line_of_finite (fun x => ?_) ((Set.finite_singleton 0).subset
    fun x hx => h₀.1 hx), hB.1, hB.2.1, hB.2.2, fun x y U W h hxy hU hW => ?_⟩
  · unfold originStrata
    split_ifs <;> decide
  have e : (nerveMap (OpenFam.preimage collapse)).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE h))) =
        ComposableArrows.mk₁ (OpenFam.single.map (homOfLE (Opens.comap_mono collapse h))) :=
    nerveMap_app_mk₁ _ _
  refine isInvertibleEdge_of_edge_eq (f := Edge.mk' (A.app _ _)) (congrArg (A.app _) e.symm) ?_
  by_cases hx : x = 0
  · obtain rfl : y = 0 := h₀.1 (hxy.symm.trans (h₀.2 hx))
    subst hx
    refine isInvertibleEdge_of_ordConnected hA _
      ((ordConnected_of_isStratifiedBasicNbhd hU).preimage_mono monotone_collapse)
      ((ordConnected_of_isStratifiedBasicNbhd hW).preimage_mono monotone_collapse) ?_ ?_
    · change collapse 0 ∈ U
      rw [collapse_of_nonpos le_rfl]
      exact hU.1
    · change collapse 1 ∈ U
      rw [collapse_of_one_le le_rfl, sub_self]
      exact hU.1
  · have hy : y ≠ 0 := fun hy => hx (h₀.1 (hxy.trans (h₀.2 hy)))
    obtain ⟨x, rfl⟩ := surjective_collapse x
    obtain ⟨y, rfl⟩ := surjective_collapse y
    obtain ⟨hU, hx'⟩ := isStratifiedBasicNbhd_comap_collapse hx hU
    obtain ⟨hW, hy'⟩ := isStratifiedBasicNbhd_comap_collapse hy hW
    exact hA.2.2.2.2 x y _ _ _ (hx'.trans hy'.symm) hU hW

end FactorizationHomology
