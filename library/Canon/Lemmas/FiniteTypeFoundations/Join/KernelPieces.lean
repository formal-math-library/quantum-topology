import Canon.FiniteTypeFoundations.LMOFunctor.BCH
import Canon.Lemmas.FiniteTypeFoundations.Join.ChordWord
import Canon.Lemmas.FiniteTypeFoundations.Join.JoinPlain
import Canon.Lemmas.Jacobi.Wheeling.SiteEmb
import Canon.Lemmas.Jacobi.Wheeling.SymmetrizationProduct

/-!
# The preimage of the chord kernel, component by component

When every component is one colour or two, the preimage of the chord kernel is the product, over
the components, of powers of struts and of terms of the series `λ(x, y; r)`.

## Main definitions and results

* `FiniteTypeFoundations.bchPart`: the term of bidegree `(i, j)` of `λ(x, y; r)`.
* `FiniteTypeFoundations.sitePiece`: the factor of one component.
* `FiniteTypeFoundations.smul_kernelPreimage_eq_prod`: the product.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.TangleDiagram

/-- The colours of a kernel are intervals or plain. -/
instance fact_kernelKinds {S Y : Type} (κ : S → SiteKind)
    [h : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)] :
    Fact (∀ t : S ⊕ Y, kernelKinds κ t = SiteKind.interval ∨ kernelKinds κ t = SiteKind.asterisk) :=
  ⟨by rintro (s | y); exacts [h.out s, Or.inr rfl]⟩

instance fact_plain {S : Type} :
    Fact (∀ _ : S, SiteKind.asterisk = SiteKind.interval ∨ SiteKind.asterisk = SiteKind.asterisk) :=
  ⟨fun _ => Or.inr rfl⟩

instance fact_intervals {S : Type} :
    Fact (∀ s : S, skeletonKinds (fun _ : S => false) s = SiteKind.interval ∨
      skeletonKinds (fun _ : S => false) s = SiteKind.asterisk) :=
  ⟨fun _ => Or.inl rfl⟩

instance fact_lineKinds :
    Fact (∀ t, lineKinds t = SiteKind.interval ∨ lineKinds t = SiteKind.asterisk) :=
  ⟨lineKinds_free⟩

/-- The term of `λ(x, y; r)` with `i` legs `x` and `j` legs `y`. -/
def bchPart (i j : ℕ) : TangleSpace ℚ (colourKinds 3) :=
  lineEquiv.symm (((i.factorial * j.factorial : ℕ) : ℚ)⁻¹ •
    TangleSpace.stack ℚ lineKinds lineKinds_free (chordPower 0 i) (chordPower 1 j))

/-- The terms of a degree make up the term of `λ(x, y; r)`. -/
theorem component_bchSeries (d : ℕ) :
    GradedCompletion.component _ d bchSeries = ∑ p ∈ Finset.antidiagonal d, bchPart p.1 p.2 := by
  rw [bchSeries, GradedCompletion.component_mk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => bchPart i j)]
  exact map_sum lineEquiv.symm _ _

/-- A power of chords is the power of the chord in the stacking algebra. -/
theorem chordPower_eq_pow (a : Colour 3) (n : ℕ) :
    chordPower a n = TangleSpace.of ℚ lineKinds (SmallDiagram.strandChord a 2) ^ n := by
  induction n with
  | zero => rw [pow_zero, TangleSpace.stack_one_def]; rfl
  | succ n ih =>
    rw [pow_succ', ← ih, chordPower, Function.iterate_succ_apply']
    rfl

variable {S Y : Type} [DecidableEq S] [DecidableEq Y]

/-- The colours of `λ(x, y; r)` on a component `s` that carries `x` and then `y`. -/
def pieceColours (s : S) (x y : Y) : Colour 3 → S ⊕ Y :=
  ![Sum.inr x, Sum.inr y, Sum.inl s]

/-- The inverse of these colours, partly. -/
def pieceColoursInv (s : S) (x y : Y) (t : S ⊕ Y) : Option (Colour 3) :=
  if t = Sum.inr x then some 0 else if t = Sum.inr y then some 1
  else if t = Sum.inl s then some 2 else none

theorem isPartialInv_pieceColours (s : S) {x y : Y} (h : x ≠ y) :
    Function.IsPartialInv (pieceColours s x y) (pieceColoursInv s x y) := by
  intro i t
  unfold pieceColoursInv pieceColours
  fin_cases i <;> split_ifs <;> simp_all [eq_comm]

omit [DecidableEq S] [DecidableEq Y] in
/-- The colours are plain. -/
theorem kinds_pieceColours (s : S) (x y : Y) (i : Colour 3) :
    kernelKinds (Y := Y) (fun _ : S => SiteKind.asterisk) (pieceColours s x y i) =
      colourKinds 3 i := by
  fin_cases i <;> rfl

omit [DecidableEq S] [DecidableEq Y] in
/-- The colour `r` becomes an interval. -/
theorem lineKinds_pieceColours (s : S) (x y : Y) (i : Colour 3) :
    kernelKinds (Y := Y) (skeletonKinds fun _ : S => false) (pieceColours s x y i) =
      lineKinds i := by
  fin_cases i <;> rfl

/-- The factor of one component in the preimage of the chord kernel with `n y` chords to `y`. -/
def sitePiece (n : Y → ℕ) (s : S) :
    List Y → TangleSpace ℚ (kernelKinds (Y := Y) fun _ : S => SiteKind.asterisk)
  | [y] => ((n y).factorial : ℚ)⁻¹ • chordClass ℚ _ (s, y) ^ n y
  | [x, y] =>
    if h : x ≠ y then
      TangleSpace.embedSites ℚ (colourKinds 3) _ (isPartialInv_pieceColours s h)
        (kinds_pieceColours s x y) (bchPart (n x) (n y))
    else 0
  | _ => 0

variable [Fintype S]

/-- The symmetrisation of a diagram all of whose reorderings are the same diagram. -/
theorem kernelSymmetrization_of_forall_iso {C : TangleDiagram (S ⊕ Y)}
    (h : ∀ π ∈ legPerms C (skeletonSites S Y),
      TangleDiagram.Iso (kernelKinds (skeletonKinds fun _ : S => false)) C (C.permLegs π.symm)) :
    kernelSymmetrization (TangleSpace.of ℚ _ C) =
      TangleSpace.of ℚ (kernelKinds (skeletonKinds fun _ : S => false)) C := by
  rw [kernelSymmetrization, symmetrization_of]
  rw [sum_map_reorderings _ nodup_skeletonSites,
    Finset.sum_congr rfl fun π hπ => TangleSpace.of_iso (h π hπ), Finset.sum_const]
  have hcard := sum_map_reorderings (D := C) (fun _ => (1 : ℕ))
    (nodup_skeletonSites (S := S) (Y := Y))
  rw [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, length_reorderings,
    Finset.sum_const, smul_eq_mul, mul_one] at hcard
  have hone : ∀ L : List (S ⊕ Y), (L.map fun t => ((C.numLegs t).factorial : ℚ)⁻¹).prod *
      ((L.map fun t => (C.numLegs t).factorial).prod : ℕ) = 1 := fun L => by
    induction L with
    | nil => simp
    | cons t L ih =>
      simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
      rw [mul_mul_mul_comm, ih, mul_one,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  rw [← hcard, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, hone, one_smul]

/-- The symmetrisation fixes the powers of a chord. -/
theorem kernelSymmetrization_chordClass_pow (p : S × Y) (n : ℕ) :
    kernelSymmetrization (chordClass ℚ _ p ^ n) =
      chordClass ℚ (kernelKinds (skeletonKinds fun _ : S => false)) p ^ n := by
  have hpow : ∀ (κ : S ⊕ Y → SiteKind)
      [Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)],
      TangleSpace.of ℚ κ (chordWord fun _ : Fin n => p) = chordClass ℚ κ p ^ n :=
    fun κ _ => (of_chordWord ℚ κ _).trans
      ((congrArg List.prod (List.ofFn_const n _)).trans (List.prod_replicate n _))
  rw [← hpow, ← hpow]
  exact kernelSymmetrization_of_forall_iso fun π hπ =>
    iso_permLegs_chordWord_const _ (fun _ => rfl) p fun x =>
      (mem_legPerms.mp (symm_mem_legPerms hπ) x).1

/-- The symmetrisation of one component is that of `λ(x, y; r)` at `r`. -/
theorem kernelSymmetrization_embedSites (s : S) {x y : Y} (h : x ≠ y)
    (z : TangleSpace ℚ (colourKinds 3)) :
    kernelSymmetrization (TangleSpace.embedSites ℚ (colourKinds 3) _
        (isPartialInv_pieceColours s h) (kinds_pieceColours s x y) z) =
      TangleSpace.embedSites ℚ lineKinds (kernelKinds (skeletonKinds fun _ : S => false))
        (isPartialInv_pieceColours s h) (lineKinds_pieceColours s x y) (lineEquiv z) := by
  induction z using TangleSpace.induction_on with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof D =>
    set hp := isPartialInv_pieceColours s h
    have hsite : ∀ l : D.L, (D.embedSites hp).site l = pieceColours s x y (D.site l) := fun l =>
      (D.embedSites hp).site_eq_of_mem ((D.embedSites_legs_apply hp _).symm ▸ D.mem_legs_site l)
    have hmem : ∀ i : Colour 3, pieceColours s x y i ∈ skeletonSites S Y ↔ i ∈ [(2 : Colour 3)] :=
      fun i => by rw [mem_skeletonSites]; fin_cases i <;> simp [pieceColours]
    have hperms : legPerms (D.embedSites hp) (skeletonSites S Y) = legPerms D [2] :=
      Finset.ext fun (π : Equiv.Perm D.L) => by
        refine mem_legPerms.trans (Iff.trans ?_ mem_legPerms.symm)
        refine forall_congr' fun (l : D.L) => and_congr ?_ (imp_congr_left (not_congr ?_))
        · exact (Iff.of_eq (congrArg₂ Eq (hsite (π l)) (hsite l))).trans hp.injective.eq_iff
        · exact (Iff.of_eq (congrArg (· ∈ skeletonSites S Y) (hsite l))).trans (hmem _)
    have hcoef : ((skeletonSites S Y).map
          fun t => (((D.embedSites hp).numLegs t).factorial : ℚ)⁻¹).prod =
        ([(2 : Colour 3)].map fun t => ((D.numLegs t).factorial : ℚ)⁻¹).prod := by
      rw [List.map_map, Finset.prod_map_toList, List.map_singleton, List.prod_singleton,
        Finset.prod_eq_single s]
      · exact congrArg (fun m : ℕ => (m.factorial : ℚ)⁻¹) (D.embedSites_numLegs_apply hp 2)
      · intro t _ ht
        have hn : (D.embedSites hp).numLegs (Sum.inl t) = 0 := List.length_eq_zero_iff.mpr
          (D.embedSites_legs_of_eq_none hp (by simp [pieceColoursInv, ht]))
        rw [Function.comp_apply, hn, Nat.factorial_zero, Nat.cast_one, inv_one]
      · exact fun hs => absurd (Finset.mem_univ s) hs
    rw [TangleSpace.embedSites_of]
    rw [show lineEquiv (TangleSpace.of ℚ (colourKinds 3) D) =
        symmetrization ℚ [(2 : Colour 3)] (colourKinds 3) lineKinds (List.nodup_singleton _)
          (fun t ht => by
            obtain rfl := List.mem_singleton.1 ht
            exact ⟨rfl, Function.update_self _ _ _⟩)
          (fun t ht => Function.update_of_ne (fun e => ht (by simp [e])) _ _)
          (TangleSpace.of ℚ (colourKinds 3) D) from rfl,
      kernelSymmetrization, symmetrization_of]
    refine Eq.trans ?_ (congrArg _
      (symmetrization_of ℚ [(2 : Colour 3)] (colourKinds 3) lineKinds _ _ _ D)).symm
    rw [sum_map_reorderings _ nodup_skeletonSites,
      sum_map_reorderings _ (List.nodup_singleton _), map_smul, map_sum, hcoef]
    refine congrArg _ ((Finset.sum_congr hperms fun π _ => ?_).trans rfl)
    rw [TangleSpace.embedSites_of]
    exact TangleSpace.of_iso (iso_embedSites_permLegs _ D hp π.symm).symm

omit [Fintype S] in
/-- A chord of `λ(x, y; r)` is a chord from the component. -/
theorem embedSites_strandChord (s : S) {x y : Y} (h : x ≠ y) {i : Colour 3} {w : Y}
    (hi : pieceColours s x y i = Sum.inr w) :
    TangleSpace.embedSites ℚ lineKinds (kernelKinds (skeletonKinds fun _ : S => false))
        (isPartialInv_pieceColours s h) (lineKinds_pieceColours s x y)
        (TangleSpace.of ℚ lineKinds (SmallDiagram.strandChord i 2)) =
      chordClass ℚ _ (s, w) := by
  rw [TangleSpace.embedSites_of]
  set hp := isPartialInv_pieceColours s h
  refine TangleSpace.of_iso (Iso.of_same (V := Empty) (L := Fin 2) rfl (fun t => ?_) ..)
  change ((pieceColoursInv s x y t).elim [] (SmallDiagram.strandChord i (2 : Colour 3)).legs :
      List (Fin 2)) =
    (if t = Sum.inr w then [0] else []) ++ if t = Sum.inl s then [1] else []
  cases hr : pieceColoursInv s x y t with
  | none =>
    have h1 : t ≠ Sum.inr w := fun e => by
      rw [e, ← hi, (hp i _).mpr rfl] at hr
      cases hr
    have h2 : t ≠ Sum.inl s := fun e => by
      rw [e, show (Sum.inl s : S ⊕ Y) = pieceColours s x y 2 from rfl, (hp 2 _).mpr rfl] at hr
      cases hr
    rw [if_neg h1, if_neg h2]
    rfl
  | some j =>
    obtain rfl := (hp j t).mp hr
    change ((if j = i then [0] else []) ++ if j = 2 then [1] else [] : List (Fin 2)) = _
    refine congrArg₂ (· ++ ·) (if_congr ?_ rfl rfl) (if_congr ?_ rfl rfl)
    · rw [← hi, hp.injective.eq_iff]
    · rw [show (Sum.inl s : S ⊕ Y) = pieceColours s x y 2 from rfl, hp.injective.eq_iff]

/-- The symmetrisation of the factor of one component. -/
theorem kernelSymmetrization_sitePiece (n : Y → ℕ) (s : S) (l : List Y)
    (hl : (∃ y, l = [y]) ∨ ∃ x y, x ≠ y ∧ l = [x, y]) :
    kernelSymmetrization (sitePiece n s l) = (l.map fun y => ((n y).factorial : ℚ)⁻¹).prod •
      (l.map fun y => chordClass ℚ (kernelKinds (skeletonKinds fun _ : S => false)) (s, y) ^
        n y).prod := by
  rcases hl with ⟨y, rfl⟩ | ⟨x, y, h, rfl⟩
  · rw [sitePiece, map_smul, kernelSymmetrization_chordClass_pow]
    simp
  · rw [sitePiece, dif_pos h, kernelSymmetrization_embedSites, bchPart,
      LinearEquiv.apply_symm_apply, map_smul, chordPower_eq_pow, chordPower_eq_pow,
      show TangleSpace.stack ℚ lineKinds lineKinds_free
          (TangleSpace.of ℚ lineKinds (SmallDiagram.strandChord 0 2) ^ n x)
          (TangleSpace.of ℚ lineKinds (SmallDiagram.strandChord 1 2) ^ n y) =
        TangleSpace.of ℚ lineKinds (SmallDiagram.strandChord 0 2) ^ n x *
          TangleSpace.of ℚ lineKinds (SmallDiagram.strandChord 1 2) ^ n y from rfl,
      TangleSpace.embedSites_mul]
    have hpow : ∀ (i : Colour 3) (w : Y), pieceColours s x y i = Sum.inr w → ∀ m : ℕ,
        TangleSpace.embedSites ℚ lineKinds (kernelKinds (skeletonKinds fun _ : S => false))
          (isPartialInv_pieceColours s h) (lineKinds_pieceColours s x y)
          (TangleSpace.of ℚ lineKinds (SmallDiagram.strandChord i 2) ^ m) =
            chordClass ℚ _ (s, w) ^ m := fun i w hi m => by
      induction m with
      | zero =>
        rw [pow_zero, pow_zero, TangleSpace.stack_one_def, TangleSpace.stack_one_def,
          TangleSpace.embedSites_of]
        exact TangleSpace.of_iso (iso_embedSites_empty _ _)
      | succ m ih => rw [pow_succ, pow_succ, TangleSpace.embedSites_mul, ih,
          embedSites_strandChord s h hi]
    rw [hpow 0 x rfl, hpow 1 y rfl]
    simp [Nat.cast_mul]
    rw [mul_comm]
    exact h

omit [Fintype S] in
/-- The factor of a component has no legs on the other components. -/
theorem sitePiece_mem_legsOnly (n : Y → ℕ) (s : S) (l : List Y) :
    sitePiece n s l ∈ TangleSpace.legsOnly ℚ
      (kernelKinds fun _ : S => SiteKind.asterisk) {t | ∀ r, t = Sum.inl r → r = s} := by
  have hchord : ∀ y, chordClass ℚ (kernelKinds fun _ : S => SiteKind.asterisk) (s, y) ∈
      TangleSpace.legsOnly ℚ (kernelKinds fun _ : S => SiteKind.asterisk)
        {t | ∀ r, t = Sum.inl r → r = s} := fun y => by
    refine TangleSpace.of_mem_legsOnly fun t ht => List.length_eq_zero_iff.mpr ?_
    obtain ⟨r, rfl, hr⟩ : ∃ r, t = Sum.inl r ∧ r ≠ s := by
      simpa only [Set.mem_ofPred_eq, not_forall, exists_prop] using ht
    change ((if (Sum.inl r : S ⊕ Y) = Sum.inr y then [0] else []) ++
      if (Sum.inl r : S ⊕ Y) = Sum.inl s then [1] else [] : List (Fin 2)) = []
    rw [if_neg Sum.inl_ne_inr, if_neg fun e => hr (Sum.inl_injective e)]
    rfl
  have hone : (1 : TangleSpace ℚ (kernelKinds (Y := Y) fun _ : S => SiteKind.asterisk)) ∈
      TangleSpace.legsOnly ℚ (kernelKinds fun _ : S => SiteKind.asterisk)
        {t | ∀ r, t = Sum.inl r → r = s} :=
    TangleSpace.of_mem_legsOnly fun _ _ => rfl
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
  · exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ ?_
    induction n x with
    | zero => exact hone
    | succ m ih => rw [pow_succ]; exact TangleSpace.mul_mem_legsOnly ih (hchord x)
  · rw [sitePiece]
    split_ifs with h
    · induction bchPart (n x) (n y) using TangleSpace.induction_on with
      | h0 => simp
      | hadd a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | hsmul r a ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
      | hof D =>
        rw [TangleSpace.embedSites_of]
        refine TangleSpace.of_mem_legsOnly fun t ht => List.length_eq_zero_iff.mpr ?_
        obtain ⟨r, rfl, hr⟩ : ∃ r, t = Sum.inl r ∧ r ≠ s := by
          simpa only [Set.mem_ofPred_eq, not_forall, exists_prop] using ht
        exact D.embedSites_legs_of_eq_none _ (by simp [pieceColoursInv, hr])
    · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

/-- The symmetrisation of a product over distinct components is the product. -/
theorem kernelSymmetrization_prod_sitePiece (n : Y → ℕ) (c : S → List Y) :
    ∀ L : List S, L.Nodup →
      (L.map fun s => sitePiece n s (c s)).prod ∈ TangleSpace.legsOnly ℚ
          (kernelKinds fun _ : S => SiteKind.asterisk) {t | ∀ r, t = Sum.inl r → r ∈ L} ∧
        kernelSymmetrization (L.map fun s => sitePiece n s (c s)).prod =
          (L.map fun s => kernelSymmetrization (sitePiece n s (c s))).prod
  | [], _ => by
    refine ⟨TangleSpace.of_mem_legsOnly fun _ _ => rfl, ?_⟩
    rw [List.map_nil, List.map_nil, List.prod_nil, List.prod_nil, TangleSpace.stack_one_def,
      TangleSpace.stack_one_def]
    exact symmetrization_of_of_numLegs_le_one _ _ _ _ _ _ _ _ fun _ _ => Nat.zero_le _
  | s :: L, hL => by
    obtain ⟨hs, hL⟩ := List.nodup_cons.mp hL
    obtain ⟨hmem, heq⟩ := kernelSymmetrization_prod_sitePiece n c L hL
    have h1 := sitePiece_mem_legsOnly n s (c s)
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    refine ⟨TangleSpace.mul_mem_legsOnly
      (TangleSpace.legsOnly_mono (T := {t | ∀ r, t = Sum.inl r → r = s})
        (T' := {t | ∀ r, t = Sum.inl r → r ∈ s :: L})
        (fun t ht r hr => List.mem_cons.mpr (Or.inl (ht r hr))) h1)
      (TangleSpace.legsOnly_mono (T := {t | ∀ r, t = Sum.inl r → r ∈ L})
        (T' := {t | ∀ r, t = Sum.inl r → r ∈ s :: L})
        (fun t ht r hr => List.mem_cons_of_mem _ (ht r hr))
        hmem), ?_⟩
    rw [← heq]
    refine symmetrization_mul _ _ _ (fun t ht => ?_) h1 hmem
    obtain ⟨r, rfl⟩ := Sum.isLeft_iff.mp (mem_skeletonSites.mp ht)
    by_cases hr : r = s
    · exact Or.inr fun h => hs (hr ▸ h r rfl)
    · exact Or.inl fun h => hr (h r rfl)

variable [Fintype Y] {c : S → List Y}
  (hc : IsJoining (skeletonKinds fun _ : Y => false) (skeletonKinds fun _ : S => false) c)

include hc in
omit [DecidableEq S] [DecidableEq Y] in
/-- The components cut up the colours. -/
theorem perm_flatMap_univ :
    ((Finset.univ : Finset S).toList.flatMap c).Perm (Finset.univ : Finset Y).toList := by
  refine (List.perm_ext_iff_of_nodup (List.nodup_flatMap.mpr
    ⟨fun s _ => hc.toIsCutting.nodup s, (Finset.nodup_toList _).imp
      fun h => hc.toIsCutting.disjoint _ _ h⟩) (Finset.nodup_toList _)).mpr fun y => ?_
  obtain ⟨s, hs⟩ := hc.toIsCutting.cover y
  exact iff_of_true (List.mem_flatMap.mpr ⟨s, Finset.mem_toList.mpr (Finset.mem_univ _), hs⟩)
    (Finset.mem_toList.mpr (Finset.mem_univ _))

/-- **The preimage of the chord kernel is the product of the factors of the components.** -/
theorem smul_kernelPreimage_eq_prod (hlen : ∀ s, (∃ y, c s = [y]) ∨ ∃ x y, c s = [x, y])
    (D : TangleDiagram Y) :
    (∏ y, ((D.numLegs y).factorial : ℚ)⁻¹) • kernelPreimage hc D =
      ((Finset.univ : Finset S).toList.map fun s => sitePiece D.numLegs s (c s)).prod := by
  have hlen' : ∀ s, (∃ y, c s = [y]) ∨ ∃ x y, x ≠ y ∧ c s = [x, y] := fun s => by
    rcases hlen s with h | ⟨x, y, h⟩
    · exact Or.inl h
    · refine Or.inr ⟨x, y, ?_, h⟩
      have := hc.toIsCutting.nodup s
      simp [h] at this
      exact this
  apply (kernelEquiv S Y).injective
  rw [map_smul, kernelPreimage, LinearEquiv.apply_symm_apply, kernelEquiv_apply,
    (kernelSymmetrization_prod_sitePiece D.numLegs c _ (Finset.nodup_toList _)).2,
    of_chordKernel ℚ _ D hc.toIsCutting fun _ => rfl,
    List.map_congr_left fun s (_ : s ∈ (Finset.univ : Finset S).toList) =>
      kernelSymmetrization_sitePiece D.numLegs s (c s) (hlen' s),
    ← Finset.prod_map_toList, ← ((perm_flatMap_univ hc).map _).prod_eq, List.map_flatMap,
    List.flatMap_def, List.prod_flatten, List.map_map]
  induction (Finset.univ : Finset S).toList with
  | nil => simp
  | cons s L ih =>
    simp only [List.map_cons, List.prod_cons, Function.comp_apply]
    rw [← ih]
    exact (smul_mul_smul_comm _ _ _ _).symm

end FiniteTypeFoundations

end
