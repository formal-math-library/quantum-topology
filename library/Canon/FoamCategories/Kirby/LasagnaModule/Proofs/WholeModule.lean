/-
The Kirby colour does not see the whole skein lasagna module.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Invariant.Assembly
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Periodicity.Discharge
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Value.Discharge
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.Assembly
import Canon.Lasagna.KhovanovTheory.Proofs.Separation.DotRows
import Canon.Lemmas.Khovanov.PlanarLeeGrading
import Canon.Lemmas.LinkPoly.CableCurl

/-!
# Kirby-coloured homology is smaller than the whole skein lasagna module

For the trivial knot with framing `-1` the part of bidegree `(0, 1)` of the lasagna module is a
line at each of the classes `±1` and is zero at the class `0`.  The Kirby colour has one half for
each parity, so Kirby-coloured homology has one line there and the whole module at least two.
So the comparison with the module can only be made class by class, one class for each parity.

## Main results

* `KhovanovB.subsingleton_homology_of_parity`: homology lives in the parity of the components.
* `FoamCat.KirbyColour.exists_isKirbyColouredKhR_not_equiv_gradedPiece`: the comparison with the
  whole module fails.
-/

open scoped Manifold ContDiff DirectSum Matrix
open Metric Module AlgebraicTopology CategoryTheory

noncomputable section

namespace KhovanovB

open Diagram in
/-- The Khovanov homology of a planar diagram vanishes in the quantum degrees whose parity is not
that of the number of components. -/
theorem subsingleton_homology_of_parity (R : Type) [CommRing R] {D : PD} (h : D.IsPlanar)
    (o : D.Orientation) {i j : ℤ} (hj : j % 2 ≠ (D.numComponentsB : ℤ) % 2) :
    Subsingleton (homology R D o i j) := by
  set i' := i + ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ)
  set j' := j - ((Finset.univ.filter fun c : D.Crossing => D.sign o c = 1).card : ℤ) +
      2 * ((Finset.univ.filter fun c : D.Crossing => D.sign o c = -1).card : ℤ) with hj'
  have hbot : bracketPiece R D i' j' = ⊥ := by
    refine eq_bot_iff.2 fun f hf => ?_
    rw [Submodule.mem_bot]
    refine funext fun x => ?_
    by_contra hx
    obtain ⟨-, hq⟩ := hf x hx
    have key := CubeDegree.qDegree_add_emod_two h o ⟨x.state, x.label⟩
    have e : CubeDegree.qDegree (⟨x.state, x.label⟩ : Σ s : D.State, D.Circle s → Bool) =
        x.qDegree := by
      simp only [EnhancedState.qDegree, CubeDegree.qDegree, CubeDegree.labelSum]
      rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter]
      push_cast
      rw [← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun C _ => ?_
      rcases Bool.eq_false_or_eq_true (x.label C) with hb | hb <;> simp [hb]
    rw [e, hq, hj'] at key
    refine hj (key ▸ ?_)
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
    ring_nf
    simp
  have : Subsingleton ↥(LinearMap.ker (differential R D) ⊓ bracketPiece R D i' j') := by
    rw [hbot, inf_bot_eq]
    infer_instance
  exact Quotient.instSubsingletonQuotient _

end KhovanovB

namespace Lasagna

variable {F : Type} [Field F] [CharZero F] {A : Theory.{0} F 2}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube L}

/-- At the class `0` the row one above the number of strands of a cable of the trivial knot with
framing `-1` is zero. -/
theorem Theory.IsKhRTwo.cableRow_add_one_eq_bot (hA : A.IsKhRTwo)
    (hL : L.IsotopicB Knot.unknot.toSphere) (hT : (T.corePair 0).sphereLinkingNumber 0 1 = -1)
    {α : Fin 1 → ℤ} (hα : α 0 = 0) (l : Multiplicity α) :
    A.cableRow T l.1 (cableSize l.1 + 1) = ⊥ := by
  obtain ⟨o, ho, hw⟩ := Kirby.ExoticTrace.exists_isDiagramOfSphere_kinkCode hL
  obtain ⟨od, -, hrow⟩ := hA.exists_finrank_cableRow_eq T ho (by rw [hw, hT]; norm_num) l.1
    (n := l.1.1 0 + l.1.2 0) rfl
  obtain ⟨hfin, hrank⟩ := hrow (cableSize l.1 + 1)
  have := KhovanovB.subsingleton_homology_of_parity ℚ
    ((LinkPoly.isPlanar_kinkCode true).cable_const (l.1.1 0 + l.1.2 0)) od (i := 0)
    (j := -(cableSize l.1 + 1) +
      (Diagram.Example.kinkCode true).writhe o * ((l.1.1 0 : ℤ) - l.1.2 0) ^ 2) (by
        rw [Diagram.PD.numComponents_cable_const, LinkPoly.numComponents_kinkCode, l.2 0, hα]
        simp only [cableSize]
        push_cast
        omega)
  exact Submodule.finrank_eq_zero.1 (hrank.trans finrank_zero_of_subsingleton)

namespace CabledHomology

variable {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} {α : Fin 1 → ℤ}

omit [CharZero F] in
/-- The part of bidegree `(0, 1)` is made of the lines of height one. -/
theorem gradedPiece_zero_one_eq_iSup :
    gradedPiece A T α (0, 1) = ⨆ l : Multiplicity α,
      (A.cableRow T l.1 (cableSize l.1 + 1)).map (cableClass A T l) := by
  rw [gradedPiece_eq_iSup]
  refine iSup_congr fun l => ?_
  rw [Fin.sum_univ_one, cableSize, add_comm]

/-- The pairing with `f` on the classes one above the number of strands in degree `0`. -/
def linePairing (A : Theory.{0} F 2) (T : Knot.Tube L) (k : (Fin 1 → ℕ) × (Fin 1 → ℕ))
    (f : (⨁ d, A.space (cable T k) d) →ₗ[F] F) : (⨁ d, A.space (cable T k) d) →ₗ[F] F :=
  DirectSum.toModule F (ℤ × ℤ) _ fun d => if d = (0, cableSize k + 1) then
    f ∘ₗ DirectSum.lof F _ (fun d => A.space (cable T k) d) d else 0

omit [CharZero F] in
/-- The values of the pairing on one bidegree. -/
theorem linePairing_lof {k : (Fin 1 → ℕ) × (Fin 1 → ℕ)}
    (f : (⨁ d, A.space (cable T k) d) →ₗ[F] F) (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    linePairing A T k f (DirectSum.lof F _ (fun d => A.space (cable T k) d) d v) =
      if d = (0, cableSize k + 1) then
        f (DirectSum.lof F _ (fun d => A.space (cable T k) d) d v) else 0 := by
  simp only [linePairing, DirectSum.toModule_lof]
  split_ifs <;> rfl

omit [CharZero F] in
/-- The pairing is fixed by the braids that fix the line. -/
theorem linePairing_comp_totalMap {k : (Fin 1 → ℕ) × (Fin 1 → ℕ)}
    {f : (⨁ d, A.space (cable T k) d) →ₗ[F] F} {b : CableBraid k}
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : E.IsBraid T b)
    (hfix : ∀ y ∈ A.cableRow T k (cableSize k + 1), A.totalMap E y = y) :
    linePairing A T k f ∘ₗ A.totalMap E = linePairing A T k f := by
  refine DirectSum.linearMap_ext F fun d => LinearMap.ext fun v => ?_
  obtain ⟨w, hw⟩ := Theory.totalMap_lof_mem_range (A := A) hE d v
  simp only [LinearMap.comp_apply]
  rw [← hw, linePairing_lof, linePairing_lof, hw]
  split_ifs with hd
  · subst hd
    rw [hfix _ (LinearMap.mem_range_self _ v)]
  · rfl

omit [CharZero F] in
/-- The pairing vanishes on a bare annulus when nothing lies above the line. -/
theorem linePairing_comp_bareMap {k : (Fin 1 → ℕ) × (Fin 1 → ℕ)}
    (f : (⨁ d, A.space (cable T (addPair k 0)) d) →ₗ[F] F)
    (hbot : A.cableRow T k (cableSize k + 3) = ⊥) :
    linePairing A T (addPair k 0) f ∘ₗ A.bareMap T k 0 = 0 := by
  refine DirectSum.linearMap_ext F fun d => LinearMap.ext fun v => ?_
  obtain ⟨w, hw⟩ := Theory.bareMap_lof_mem_range (A := A) (T := T) (k := k) (i := 0) d v
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  rw [← hw, linePairing_lof, hw]
  split_ifs with hd
  · obtain rfl : d = (0, cableSize k + 3) := hd.trans (by rw [cableSize_addPair]; ring_nf)
    rw [(Submodule.eq_bot_iff _).1 hbot _ (LinearMap.mem_range_self _ v), map_zero, map_zero]
  · rfl

omit [CharZero F] in
/-- The pairings agree along a dotted annulus when their functionals agree on the line. -/
theorem linePairing_comp_dottedBareMap {k : (Fin 1 → ℕ) × (Fin 1 → ℕ)}
    {f : (⨁ d, A.space (cable T (addPair k 0)) d) →ₗ[F] F}
    {g : (⨁ d, A.space (cable T k) d) →ₗ[F] F}
    (hfg : ∀ y ∈ A.cableRow T k (cableSize k + 1), f (A.dottedBareMap T x k y) = g y) :
    linePairing A T (addPair k 0) f ∘ₗ A.dottedBareMap T x k = linePairing A T k g := by
  refine DirectSum.linearMap_ext F fun d => LinearMap.ext fun v => ?_
  obtain ⟨u, hu⟩ := Theory.bareMap_lof_mem_range (A := A) (T := T) (k := k) (i := 0) d v
  obtain ⟨w, hw⟩ := Theory.strandDot_lof_mem_range (T := T) (A := A) (Strand.newPos k 0) x d u
  rw [hu] at hw
  show linePairing A T (addPair k 0) f (A.strandDot T (Strand.newPos k 0) x
    (A.bareMap T k 0 (DirectSum.lof F _ (fun d => A.space (cable T k) d) d v))) = _
  rw [← hw, LinearMap.comp_apply, linePairing_lof, linePairing_lof, hw]
  by_cases hd : d = (0, cableSize k + 1)
  · subst hd
    rw [if_pos rfl, if_pos (by rw [cableSize_addPair, Prod.mk_add_mk, Prod.mk.injEq]; omega)]
    exact hfg _ (LinearMap.mem_range_self _ v)
  · rw [if_neg hd, if_neg]
    rw [cableSize_addPair]
    intro h
    refine hd (Prod.ext ?_ ?_) <;> simp [Prod.ext_iff] at h <;> omega

/-- A top line gives one line in bidegree `(0, 1)`: it is spanned by one class, not zero. -/
theorem exists_ne_zero_span_eq_gradedPiece (hA : A.IsKhRTwo) (hx : A.IsDot x)
    (hfac : ∀ l, A.FactorsThroughSymmetricGroups T l) (hα : α 0 = 1 ∨ α 0 = -1)
    (hline : A.IsTopLine T x α 1) (htube : ∀ l : Multiplicity α, A.TubeRelation T l.1 x) :
    ∃ c, c ≠ 0 ∧ Submodule.span F {c} = gradedPiece A T α (0, 1) := by
  classical
  obtain ⟨e, he⟩ := hline.exists_generators hα
  have hdual : ∀ l, ∃ f : (⨁ d, A.space (cable T l.1) d) →ₗ[F] F, f (e l) = 1 := fun l => by
    obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective
      (LinearMap.toSpanSingleton F _ (e l)) (LinearMap.ker_toSpanSingleton F (he l).2.1)
    exact ⟨f, by simpa using LinearMap.congr_fun hf 1⟩
  choose f hf using hdual
  have hfg : ∀ l : Multiplicity α, ∀ y ∈ A.cableRow T l.1 (cableSize l.1 + 1),
      f (l.addPair 0) (A.dottedBareMap T x l.1 y) = f l y := fun l y hy => by
    obtain ⟨s, rfl⟩ := hline.exists_smul l (e l) (he l).1 (he l).2.1 y hy
    have h1 : f (l.addPair 0) (A.dottedBareMap T x l.1 (e l)) = 1 := (he l).2.2 ▸ hf _
    rw [map_smul]
    exact ((f (l.addPair 0)).map_smul s _).trans
      (by rw [map_smul, hf l]; exact congrArg (s • ·) h1)
  let ψ : ∀ l : Multiplicity α, (⨁ d, A.space (cable T l.1) d) →ₗ[F] F :=
    fun l => linePairing A T l.1 (f l)
  let Φ : CableSum A T α →ₗ[F] F := DirectSum.toModule F (Multiplicity α × (ℤ × ℤ)) _ fun q =>
    ψ q.1 ∘ₗ DirectSum.lof F _ (fun d => A.space (cable T q.1.1) d) q.2
  have hΦ : ∀ (l : Multiplicity α) d (v : A.space (cable T l.1) d),
      Φ (DirectSum.of (fun q : Multiplicity α × (ℤ × ℤ) => A.space (cable T q.1.1) q.2) (l, d) v) =
        ψ l (DirectSum.of (fun d => A.space (cable T l.1) d) d v) := fun l d v => by
    simp only [Φ, ← DirectSum.lof_eq_of F]
    erw [DirectSum.toModule_lof]
    rfl
  have hker : cabledRelators A T α ⊆ LinearMap.ker Φ := by
    rintro r (⟨l, b, E, d, v, hE, rfl⟩ | ⟨l, i, E, y, d, v, hy, hE, rfl⟩ |
      ⟨l, i, E, j, y, d, v, hj, hE, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hΦ, hΦ, sub_eq_zero, ← A.totalMap_of]
      exact (LinearMap.congr_fun (linePairing_comp_totalMap hE
        fun z hz => hline.totalMap_eq_self hA hα hfac htube l hE hz) _).symm
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : y = x := Theory.isDot_unique hA.hasUnlinkValues hy hx
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hΦ, sub_eq_zero]
      refine Eq.trans ?_ (hΦ (l.addPair 0) _ _).symm
      erw [← A.dotMap_of]
      exact ((congrArg (ψ (l.addPair 0)) (LinearMap.congr_fun
        (A.dotMap_eq_strandDot_comp_bareMap hE
          (Even.zero : Even ((0, ((2 : ℕ) : ℤ) - 1) : ℤ × ℤ).1) y) _)).trans
        (LinearMap.congr_fun (linePairing_comp_dottedBareMap (hfg l)) _)).symm
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain ⟨c, hc⟩ := Theory.exists_dotMap_eq_smul_bareMap hA.hasUnlinkValues hE
        (show j < 1 by norm_num at hj; exact hj) y
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      refine (hΦ (l.addPair 0) _ _).trans ?_
      erw [← A.dotMap_of]
      refine (congrArg (ψ (l.addPair 0)) (LinearMap.congr_fun hc _)).trans ?_
      exact ((ψ (l.addPair 0)).map_smul c _).trans ((congrArg (c • ·) (LinearMap.congr_fun
        (linePairing_comp_bareMap (f (l.addPair 0)) (hline.row_eq_bot l _ (by omega)))
        (DirectSum.of (fun q => A.space (cable T l.1) q) d v))).trans (smul_zero c))
  obtain ⟨k₀, hk₀⟩ : ∃ l : Multiplicity α, cableSize l.1 = 1 := by
    refine ⟨⟨(fun _ => (α 0).toNat, fun _ => (-α 0).toNat), fun i => ?_⟩, ?_⟩
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp only
      omega
    · rcases hα with h | h <;> simp [cableSize, h]
  refine ⟨cableClass A T k₀ (e k₀), fun h0 => ?_, le_antisymm ?_ ?_⟩
  · obtain ⟨⟨v, hv⟩, -, -⟩ := he k₀
    rw [← hv, cableClass_lof] at h0
    have h1 := Submodule.span_le.2 hker ((Submodule.Quotient.mk_eq_zero _).1 h0)
    erw [LinearMap.mem_ker, hΦ, ← DirectSum.lof_eq_of F] at h1
    rw [linePairing_lof, if_pos rfl, hv, hf] at h1
    exact one_ne_zero h1
  · rw [Submodule.span_singleton_le_iff_mem, gradedPiece_zero_one_eq_iSup]
    exact Submodule.mem_iSup_of_mem k₀ ⟨_, (he k₀).1, rfl⟩
  · rw [gradedPiece_zero_one_eq_iSup]
    refine iSup_le fun l => ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨s, rfl⟩ := hline.exists_smul l (e l) (he l).1 (he l).2.1 y hy
    rw [map_smul]
    refine Submodule.smul_mem _ s (Submodule.mem_span_singleton.2 ⟨1, ?_⟩)
    rw [one_smul]
    have key : ∀ n : ℕ, ∀ l : Multiplicity α, cableSize l.1 ≤ n →
        cableClass A T l (e l) = cableClass A T k₀ (e k₀) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro l hl
        rcases cableSize_eq_one_or hα l with h | ⟨l', rfl⟩
        · rw [Multiplicity.eq_of_cableSize_eq_one h hk₀]
        · change cableSize (addPair l'.1 0) ≤ _ at hl
          rw [cableSize_addPair] at hl
          have h0 : 0 ≤ cableSize l'.1 :=
            add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
          rw [(he l').2.2]
          exact (LinearMap.congr_fun (cableClass_strandDot_bareMap l' 0 hx) (e l')).trans
            (ih (cableSize l'.1).toNat (by omega) l' (Int.self_le_toNat _))
    exact (key (cableSize l.1).toNat l (Int.self_le_toNat _)).symm

end CabledHomology

end Lasagna

namespace FoamCat.KirbyColour

open Lasagna

/-- **Kirby-coloured homology is not the whole skein lasagna module.**  For every algebra of
`gl₂` Khovanov–Rozansky homology there are a framed link, a 2-handlebody of it and a
Kirby-coloured homology of it that is not isomorphic, in some bidegree, to the part of that
bidegree of the whole module with empty boundary link: the trivial knot with framing `-1`, in
bidegree `(0, 1)`. -/
theorem exists_isKirbyColouredKhR_not_equiv_gradedPiece {k : Type} [Field k] [CharZero k]
    {A : Theory.{0} k 2} (hA : A.IsKhRTwo) :
    ∃ (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)) (T : Knot.Tube L.toLink) (W : Type)
      (_ : TopologicalSpace W) (_ : T2Space W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (o : Manifold.Orientation (𝓡∂ 4) W)
      (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin 1 → ℂ × ℂ → W),
      IsKirbyColouredKhR A L H ∧ L.IsFramedBy T ∧ IsHandleMaps o T g η ∧
      ∃ p, IsEmpty (H p ≃ₗ[k]
        ↥(SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) p)) := by
  let L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
    ⟨Knot.SphereTube.greatCircle, fun _ => -1⟩
  obtain ⟨T, -, hT⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq Knot.SphereTube.greatCircle
      fun _ => -1
  have hlk : (T.corePair 0).sphereLinkingNumber 0 1 = -1 := hT 0
  obtain ⟨W, _, _, _, _, o, g, η, hW⟩ := exists_isHandleMaps T
  obtain ⟨K, T', hK, hf⟩ := exists_tube_framing L
  obtain ⟨Φ, hΦ⟩ := exists_isCablingFunctor_isKhRTwo hA T' 0
  obtain ⟨H, hH⟩ := exists_isKirbyColouredKhR_of_cablingFunctor hK hf hΦ
  refine ⟨L, H, T, W, _, inferInstance, _, inferInstance, o, g, η, hH, hT, hW, (0, 1),
    ⟨fun E => ?_⟩⟩
  obtain ⟨κ, hκ, Ψ, hr, hg, -⟩ := hW.exists_isHandleCoordinates_equiv_of_isKhRTwo hA
  have h2 : HasTwoHandleEquiv A T o g η := ⟨κ, hκ, Ψ, hr, hg⟩
  -- the line at the class `1`
  have hiso := Lasagna.isotopic_greatCircle_unknot
  have dots : ∀ x, A.IsDot x → ∀ l : Multiplicity fun _ : Fin 1 => (1 : ℤ),
      ∀ u ∈ A.cableRow T l.1 (cableSize l.1 + 1 - 2),
        (∀ a : Strand l.1, A.strandDot T a x u = 0) → u = 0 := fun x hx l _ hu hd =>
    hA.eq_zero_of_strandDot_unknot hx hiso hlk (Or.inl rfl) l hu hd
  obtain ⟨x, hx, hmap, hdot, htube⟩ := hA.exists_topLine_unknot hlk
    (fun x hx l u hu => dots x hx (l.addPair 0) u (by
      have he : cableSize (l.addPair 0).1 + 1 - 2 = cableSize l.1 + 1 := by
        rw [show cableSize (l.addPair 0).1 = cableSize l.1 + 2 from cableSize_addPair l.1]
        ring
      rw [he]
      exact hu))
    (fun x hx l hl a => hA.exists_dot_ne_zero_unknot hiso hlk (Or.inl rfl) l
      hl (fun u hu => dots x hx l u
        (by rwa [hl, show (1 : ℤ) + 1 - 2 = 1 - 1 by norm_num])) a)
    fun x hx l => (hA.hasSaddleRelation hx T).tubeRelation l.1
  have hb := hA.cableRow_bounds_unknot (T := T) hiso hlk (α := fun _ => 1) (Or.inl rfl)
  obtain ⟨c, hc, hspan⟩ := CabledHomology.exists_ne_zero_span_eq_gradedPiece hA hx
    (fun l => hA.factorsThroughSymmetricGroups T l) (Or.inl rfl)
    ⟨fun l => (hb l).1, fun l => (hb l).2.1, fun l => (hb l).2.2, hmap, hdot⟩ htube
  -- the classes `0`, `1` and `-1` in bidegree `(0, 1)`
  let P : (Fin 1 → ℤ) → Submodule k (SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W)) :=
    fun α => SkeinModule.classPiece o A (κ.symm α) ⊓
      SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) (0, 1)
  obtain ⟨e1⟩ := nonempty_equiv_gradedPiece h2 hκ (fun _ => 1) ((0, 1) : ℤ × ℤ)
  have h1 : finrank k ↥(P fun _ => 1) = 1 := by
    rw [← e1.finrank_eq, ← hspan, finrank_span_singleton hc]
  have hneg : finrank k ↥(P fun _ => -1) = 1 := by
    have hform : formDegree L (fun _ => -1) = formDegree L (fun _ => 1) := by
      rw [show (fun _ : Fin 1 => (-1 : ℤ)) = -(fun _ : Fin 1 => (1 : ℤ)) from rfl]
      simp only [formDegree, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
    obtain ⟨π⟩ := hasPeriodicity_isKhRTwo hA L T hT (fun _ => -1) (fun _ => 1)
      (fun _ => ⟨-1, by norm_num⟩) ((0, 1) + formDegree L fun _ => 1)
    rw [hform, add_sub_cancel_right] at π
    obtain ⟨e2⟩ := nonempty_equiv_gradedPiece h2 hκ (fun _ => -1) ((0, 1) : ℤ × ℤ)
    rw [← e2.finrank_eq, π.finrank_eq, e1.finrank_eq, h1]
  have h0 : P (fun _ => 0) = ⊥ := by
    obtain ⟨e0⟩ := nonempty_equiv_gradedPiece h2 hκ (fun _ => 0) ((0, 1) : ℤ × ℤ)
    have hz : CabledHomology.gradedPiece A T (fun _ => 0) (0, 1) = ⊥ := by
      rw [CabledHomology.gradedPiece_zero_one_eq_iSup]
      exact iSup_eq_bot.2 fun l => by
        rw [hA.cableRow_add_one_eq_bot hiso hlk rfl l, Submodule.map_bot]
    rw [← Submodule.subsingleton_iff_eq_bot]
    have : Subsingleton ↥(CabledHomology.gradedPiece A T (fun _ => 0) ((0, 1) : ℤ × ℤ)) := by
      rw [hz]; infer_instance
    exact e0.symm.toEquiv.subsingleton
  -- the coloured homology has one line, the module two
  obtain ⟨eH⟩ : Nonempty (H (0, 1) ≃ₗ[k] ((a : Fin 1 → Fin 2) →
      ↥(P fun i => ((a i).val : ℤ)))) := by
    obtain ⟨e⟩ := nonempty_equiv_classPieces
      (hasCabledValue_of hA (exists_isHandleValue hA) 0 L) hT h2 hκ hH (0, 1)
    exact ⟨e.trans (LinearEquiv.piCongrRight fun a => LinearEquiv.ofEq _ _
      (by rw [Pi.zero_apply]; exact congrArg _ (congrArg _ (sub_zero _))))⟩
  have hP0 : P (fun _ => ((0 : Fin 2).val : ℤ)) = ⊥ := h0
  have hP1 : finrank k ↥(P fun _ => ((1 : Fin 2).val : ℤ)) = 1 := h1
  have hcl : ∀ a : Fin 1 → Fin 2, (fun i => ((a i).val : ℤ)) = fun _ => ((a 0).val : ℤ) :=
    fun a => funext fun i => by rw [Subsingleton.elim i 0]
  have hfin : ∀ a : Fin 1 → Fin 2, FiniteDimensional k ↥(P fun i => ((a i).val : ℤ)) := fun a => by
    rw [hcl]
    match a 0 with
    | 0 => rw [hP0]; infer_instance
    | 1 => exact Module.finite_of_finrank_eq_succ hP1
  have hH1 : finrank k (H (0, 1)) = 1 := by
    rw [eH.finrank_eq]
    refine (Module.finrank_pi_fintype k).trans ?_
    rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp, Fin.sum_univ_two]
    change finrank k ↥(P fun _ => ((0 : Fin 2).val : ℤ)) +
      finrank k ↥(P fun _ => ((1 : Fin 2).val : ℤ)) = 1
    rw [hP0, hP1, finrank_bot]
  have : FiniteDimensional k (H (0, 1)) := Module.finite_of_finrank_eq_succ hH1
  have : FiniteDimensional k
      ↥(SkeinModule.gradedPiece A o (OrientedFramedLink.empty (𝓡∂ 4) W) (0, 1)) :=
    Module.Finite.equiv E
  have : FiniteDimensional k ↥(P fun _ => 1) := Module.finite_of_finrank_eq_succ h1
  have : FiniteDimensional k ↥(P fun _ => -1) := Module.finite_of_finrank_eq_succ hneg
  have hdis : Disjoint (P fun _ => 1) (P fun _ => -1) := by
    refine ((SkeinModule.iSupIndep_classPiece (o := o) (A := A)).pairwiseDisjoint ?_).mono
      inf_le_left inf_le_left
    exact fun h => by simpa using congrFun (κ.symm.injective h) 0
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (P fun _ => 1) (P fun _ => -1)
  rw [hdis.eq_bot, finrank_bot, h1, hneg] at hsum
  have hle := Submodule.finrank_mono
    (sup_le (inf_le_right : P (fun _ => 1) ≤ _) (inf_le_right : P (fun _ => -1) ≤ _))
  rw [← E.finrank_eq, hH1] at hle
  have h2le : finrank k ↥((P fun _ => 1) ⊔ P fun _ => -1) ≤ 1 := hle
  omega

end FoamCat.KirbyColour

end
