/-
The categorified projector on two strands, summand by summand.
-/
import Canon.Khovanov.JonesWenzlProjector.Projector
import Canon.Lemmas.BarNatan.JonesWenzl.QuantumShift
import Canon.Lemmas.BarNatan.JonesWenzl.TwoStrandCobordisms
import Canon.Lemmas.BarNatan.JonesWenzl.Uniqueness
import Canon.Lemmas.Homology.SequenceComplex

/-!
# The projector on two strands

The complex `1 → e{1} → e{3} → e{5} → ⋯` with `1` in degree `0`, whose first map is the saddle
and whose further maps are alternately the difference and the sum of the dots on the two arcs of
the turnback, is a categorified projector on two strands.

## Main definitions and results

* `BarNatan.twoStrandProjector`: the complex.
* `BarNatan.isCategorifiedProjector_twoStrandProjector`: it is a categorified projector.
* `BarNatan.nonempty_homotopyEquiv_categorifiedProjector_two`: it is the projector on two strands.
-/

open CategoryTheory Limits

noncomputable section

namespace BarNatan

open TemperleyLiebB (Diagram)

attribute [local instance] additive_mapMat

namespace TwoStrand

variable (R : Type) [CommRing R]

/-- The summand in the degree `-k`. -/
def obj : ℕ → ShiftedDotted R (2 + 2)
  | 0 => ShiftedDotted.of R strands 0
  | k + 1 => ShiftedDotted.of R turn (2 * k + 1)

/-- A dotted cobordism of the degree of the shifts is a morphism of degree `0`. -/
theorem homMk_mem_shiftedHom {k : ℕ} {O O' : Smoothing k} (C : DottedCobordism O O') {m m' : ℤ}
    (h : C.deg = m - m') :
    Cob3Dotl.homMk R C ∈ Cob3Dotl.shiftedHom R ⟨Cob3Dotl.of R O, m⟩ ⟨Cob3Dotl.of R O', m'⟩ := by
  change Cob3Dotl.homMk R C ∈ Cob3Dotl.homogeneous R O O' (m - m')
  rw [← h]
  exact Cob3Dotl.homMk_mem_homogeneous C

/-- A dot on the upper arc. -/
def upper (k : ℕ) : obj R (k + 1) ⟶ obj R (k + 2) :=
  ShiftedDotted.homMk R (Cob3Dotl.homMk R dotUpper)
    (homMk_mem_shiftedHom R _ (by rw [deg_dotUpper]; push_cast; ring))

/-- A dot on the lower arc. -/
def lower (k : ℕ) : obj R (k + 1) ⟶ obj R (k + 2) :=
  ShiftedDotted.homMk R (Cob3Dotl.homMk R dotLower)
    (homMk_mem_shiftedHom R _ (by rw [deg_dotLower]; push_cast; ring))

/-- The saddle out of the strands. -/
def first : obj R 0 ⟶ obj R 1 :=
  ShiftedDotted.homMk R (Cob3Dotl.homMk R saddle)
    (homMk_mem_shiftedHom R _ (by rw [deg_saddle]; norm_num))

/-- The map out of the degree `-k`. -/
def diff : ∀ k, obj R k ⟶ obj R (k + 1)
  | 0 => first R
  | k + 1 => if Even k then upper R k - lower R k else upper R k + lower R k

theorem diff_hom (k : ℕ) :
    (diff R (k + 1)).hom = if Even k then Cob3Dotl.homMk R dotUpper - Cob3Dotl.homMk R dotLower
      else Cob3Dotl.homMk R dotUpper + Cob3Dotl.homMk R dotLower := by
  simp only [diff]
  split <;> rfl

/-- Neighbouring maps compose to zero. -/
theorem diff_comp : ∀ k, diff R k ≫ diff R (k + 1) = 0
  | 0 => WideSubcategory.hom_ext _ ((congrArg (Cob3Dotl.homMk R saddle ≫ ·) (diff_hom R 0)).trans
      (by rw [if_pos Even.zero]; exact saddle_comp_sub R))
  | k + 1 => WideSubcategory.hom_ext _ ((congrArg₂ (· ≫ ·) (diff_hom R k)
      (diff_hom R (k + 1))).trans (by
        rcases Nat.even_or_odd k with he | ho
        · rw [if_pos he, if_neg (Nat.not_even_iff_odd.2 he.add_one)]
          exact (diff_comp_sum R).1
        · rw [if_neg (Nat.not_even_iff_odd.2 ho), if_pos ho.add_one]
          exact (diff_comp_sum R).2))

end TwoStrand

open TwoStrand

/-- **The projector on two strands**, `1 → e{1} → e{3} → ⋯`. -/
def twoStrandProjector (R : Type) [CommRing R] :
    ChainComplex (Mat_ (ShiftedDotted R (2 + 2))) ℤ :=
  Mat_.sequenceComplex (obj R) (diff R) (diff_comp R)

namespace TwoStrand

variable {R : Type} [CommRing R]

/-- The cap as a shifted smoothing. -/
abbrev capShifted (R : Type) [CommRing R] : ShiftedDotted R (2 + 0) :=
  ShiftedDotted.of R capArc 0

/-- A cobordism below the cap, as a stacked morphism. -/
theorem stackTop_map_hom {O O' : Smoothing (2 + 2)} {m m' : ℤ} (C : DottedCobordism O O')
    (hC : Cob3Dotl.homMk R C ∈
      Cob3Dotl.shiftedHom R ⟨Cob3Dotl.of R O, m⟩ ⟨Cob3Dotl.of R O', m'⟩) :
    HEq ((stackTop 2 (capShifted R)).map (ShiftedDotted.homMk R (X := ShiftedDotted.of R O m)
        (Y := ShiftedDotted.of R O' m') (Cob3Dotl.homMk R C) hC)).hom
      (Cob3Dotl.homMk R ((stackArcs 2 2 0).dotMap (underCapCob C))) := by
  rw [← ArcDiagram.dotlMap_homMk R (stackArcs 2 2 0) (isDrawable_stackArcs 2 2 0) (underCapCob C)]
  have e : ∀ P : Smoothing (2 + 2), (fun i => Cob3Dotl.smoothing R
      ((stackSlots (capShifted R) (ShiftedDotted.of R P m) i).obj.obj)) = underCap P := fun P =>
    funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have e' : ∀ (P : Smoothing (2 + 2)) (s : ℤ),
      (fun i => (stackSlots (capShifted R) (ShiftedDotted.of R P s) i).obj.obj) =
        fun i => Cob3Dotl.of R (underCap P i) := fun P s =>
    funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have key : ∀ (A A' B B' : ∀ i : Fin 2, Cob3Dotl R (stackSizes 2 2 0 i)) (_ : A = A') (_ : B = B')
      (f : ∀ i, A i ⟶ B i) (g : ∀ i, A' i ⟶ B' i) (_ : ∀ i, HEq (f i) (g i)),
      HEq ((stackArcs 2 2 0).dotlMap R (isDrawable_stackArcs 2 2 0) f)
        ((stackArcs 2 2 0).dotlMap R (isDrawable_stackArcs 2 2 0) g) := by
    rintro A A' B B' rfl rfl f g hfg
    rw [show f = g from funext fun i => eq_of_heq (hfg i)]
  refine key _ _ _ _ (e' O m) (e' O' m') _ _ fun i => ?_
  fin_cases i
  · exact heq_of_eq (Cob3Dotl.homMk_id R capArc).symm
  · exact HEq.rfl

/-- The shift under the cap. -/
theorem shift_underCap (O : Smoothing (2 + 2)) (m : ℤ) :
    ((stackTop 2 (capShifted R)).obj (ShiftedDotted.of R O m)).shift = m :=
  (shift_stackObj _ _).trans (zero_add m)

/-- The smoothing under the cap. -/
theorem smoothing_underCap (O : Smoothing (2 + 2)) (m : ℤ) :
    (stackTop 2 (capShifted R)).obj (ShiftedDotted.of R O m) =
      ShiftedDotted.of R (capped O) m := by
  have h : (fun i => Cob3Dotl.smoothing R
      ((stackSlots (capShifted R) (ShiftedDotted.of R O m) i).obj.obj)) = underCap O :=
    funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  refine ShiftedDotted.eq_of_obj_eq ?_ (shift_underCap O m)
  exact congrArg (fun P => Cob3Dotl.of R ((stackArcs 2 2 0).smoothing P)) h

/-- The stacked morphism, carried to the smoothings under the cap. -/
theorem stackTop_map {O O' : Smoothing (2 + 2)} {m m' : ℤ} (C : DottedCobordism O O')
    (hC : Cob3Dotl.homMk R C ∈
      Cob3Dotl.shiftedHom R ⟨Cob3Dotl.of R O, m⟩ ⟨Cob3Dotl.of R O', m'⟩)
    (f : ShiftedDotted.of R (capped O) m ⟶ ShiftedDotted.of R (capped O') m')
    (hf : f.hom = Cob3Dotl.homMk R ((stackArcs 2 2 0).dotMap (underCapCob C))) :
    (stackTop 2 (capShifted R)).map (ShiftedDotted.homMk R (X := ShiftedDotted.of R O m)
        (Y := ShiftedDotted.of R O' m') (Cob3Dotl.homMk R C) hC) =
      eqToHom (smoothing_underCap O m) ≫ f ≫ eqToHom (smoothing_underCap O' m').symm := by
  have := ShiftedDotted.eqToHom_square (smoothing_underCap O m) (smoothing_underCap O' m')
    ((stackTop 2 (capShifted R)).map (ShiftedDotted.homMk R (X := ShiftedDotted.of R O m)
      (Y := ShiftedDotted.of R O' m') (Cob3Dotl.homMk R C) hC)) f
    ((stackTop_map_hom C hC).trans (heq_of_eq hf.symm))
  rw [← Category.assoc, ← this, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

variable (R)

/-- The objects under the cap. -/
def cappedObj : ℕ → ShiftedDotted R (2 + 0)
  | 0 => ShiftedDotted.of R (capped strands) 0
  | k + 1 => ShiftedDotted.of R (capped turn) (2 * k + 1)

/-- They are the stacks with the cap. -/
theorem stackTop_obj : ∀ k, (stackTop 2 (capShifted R)).obj (obj R k) = cappedObj R k
  | 0 => smoothing_underCap strands 0
  | k + 1 => smoothing_underCap turn (2 * k + 1)

/-- The maps backwards under the cap. -/
def back : ∀ k, cappedObj R (k + 1) ⟶ cappedObj R k
  | 0 => ShiftedDotted.homMk R (Cob3Dotl.homMk R death)
      (homMk_mem_shiftedHom R _ (by rw [deg_death]; norm_num))
  | k + 1 => ShiftedDotted.homMk R (Cob3Dotl.homMk R deathBirth)
      (homMk_mem_shiftedHom R _ (by rw [deg_deathBirth]; push_cast; ring))

/-- The maps of the projector under the cap, without the shifts. -/
def cappedDiff : ∀ k, (cappedObj R k).obj.obj ⟶ (cappedObj R (k + 1)).obj.obj
  | 0 => Cob3Dotl.homMk R split
  | k + 1 => if Even k then Cob3Dotl.homMk R dotCircle - Cob3Dotl.homMk R dotArc
      else Cob3Dotl.homMk R dotCircle + Cob3Dotl.homMk R dotArc

/-- The maps of the projector under the cap. -/
theorem stackTop_diff (k : ℕ) :
    ∃ f : cappedObj R k ⟶ cappedObj R (k + 1),
      (stackTop 2 (capShifted R)).map (diff R k) =
          eqToHom (stackTop_obj R k) ≫ f ≫ eqToHom (stackTop_obj R (k + 1)).symm ∧
        f.hom = cappedDiff R k := by
  cases k with
  | zero =>
    let f : cappedObj R 0 ⟶ cappedObj R 1 := ShiftedDotted.homMk R (Cob3Dotl.homMk R split)
      (homMk_mem_shiftedHom R _ (by rw [← dotMap_saddle]; decide +kernel))
    exact ⟨f, stackTop_map saddle _ f (congrArg (Cob3Dotl.homMk R) dotMap_saddle).symm, rfl⟩
  | succ k =>
    let fc : cappedObj R (k + 1) ⟶ cappedObj R (k + 2) :=
      ShiftedDotted.homMk R (Cob3Dotl.homMk R dotCircle) (homMk_mem_shiftedHom R _
        (by rw [show dotCircle.deg = -2 by decide +kernel]; push_cast; ring))
    let fa : cappedObj R (k + 1) ⟶ cappedObj R (k + 2) :=
      ShiftedDotted.homMk R (Cob3Dotl.homMk R dotArc) (homMk_mem_shiftedHom R _
        (by rw [show dotArc.deg = -2 by decide +kernel]; push_cast; ring))
    have eu : (stackTop 2 (capShifted R)).map (upper R k) =
        eqToHom (stackTop_obj R (k + 1)) ≫ fc ≫ eqToHom (stackTop_obj R (k + 2)).symm :=
      stackTop_map dotUpper _ fc (congrArg (Cob3Dotl.homMk R) dotMap_dotUpper).symm
    have el : (stackTop 2 (capShifted R)).map (lower R k) =
        eqToHom (stackTop_obj R (k + 1)) ≫ fa ≫ eqToHom (stackTop_obj R (k + 2)).symm :=
      stackTop_map dotLower _ fa (congrArg (Cob3Dotl.homMk R) dotMap_dotLower).symm
    refine ⟨if Even k then fc - fa else fc + fa, ?_, ?_⟩
    · simp only [diff]
      split
      · rw [Functor.map_sub, eu, el, Preadditive.sub_comp, Preadditive.comp_sub]
      · rw [Functor.map_add, eu, el, Preadditive.add_comp, Preadditive.comp_add]
    · simp only [cappedDiff]
      by_cases hk : Even k
      · exact (congrArg (fun g => InducedWideCategory.Hom.hom g) (if_pos hk)).trans (if_pos hk).symm
      · exact (congrArg (fun g => InducedWideCategory.Hom.hom g) (if_neg hk)).trans (if_neg hk).symm

/-- The equations of the contraction, without the shifts. -/
theorem cappedDiff_back :
    cappedDiff R 0 ≫ (back R 0).hom = 𝟙 _ ∧
      ∀ k, (back R k).hom ≫ cappedDiff R k + cappedDiff R (k + 1) ≫ (back R (k + 1)).hom = 𝟙 _ := by
  have hA := deathBirth_comp_dotArc R
  have hC := circleCut R
  refine ⟨split_comp_death R, fun k => ?_⟩
  cases k with
  | zero =>
    simp only [cappedDiff, back]
    change Cob3Dotl.homMk R death ≫ Cob3Dotl.homMk R split +
      (Cob3Dotl.homMk R dotCircle - Cob3Dotl.homMk R dotArc) ≫ Cob3Dotl.homMk R deathBirth = _
    rw [merge_comp_split_cut, Preadditive.sub_comp]
    exact Eq.trans (by abel) hC
  | succ k =>
    rcases Nat.even_or_odd k with he | ho
    · refine Eq.trans (b := Cob3Dotl.homMk R deathBirth ≫
          (Cob3Dotl.homMk R dotCircle - Cob3Dotl.homMk R dotArc) +
            (Cob3Dotl.homMk R dotCircle + Cob3Dotl.homMk R dotArc) ≫ Cob3Dotl.homMk R deathBirth)
        (congrArg₂ (· + ·) (congrArg ((back R (k + 1)).hom ≫ ·) (if_pos he))
          (congrArg (· ≫ _) (if_neg (Nat.not_even_iff_odd.2 he.add_one)))) ?_
      rw [Preadditive.comp_sub, Preadditive.add_comp, hA]
      exact Eq.trans (by abel) hC
    · refine Eq.trans (b := Cob3Dotl.homMk R deathBirth ≫
          (Cob3Dotl.homMk R dotCircle + Cob3Dotl.homMk R dotArc) +
            (Cob3Dotl.homMk R dotCircle - Cob3Dotl.homMk R dotArc) ≫ Cob3Dotl.homMk R deathBirth)
        (congrArg₂ (· + ·) (congrArg ((back R (k + 1)).hom ≫ ·)
          (if_neg (Nat.not_even_iff_odd.2 ho))) (congrArg (· ≫ _) (if_pos ho.add_one))) ?_
      rw [Preadditive.comp_add, Preadditive.sub_comp, hA]
      exact Eq.trans (by abel) hC

/-- The cap makes the complex contractible. -/
theorem isContractibleOn_stackTop :
    (((stackTop 2 (capShifted R)).mapMat_.mapHomologicalComplex (ComplexShape.down ℤ)).obj
      (twoStrandProjector R)).IsContractibleOn Set.univ := by
  obtain ⟨h0, hs⟩ := cappedDiff_back R
  choose f hf hfh using stackTop_diff R
  refine Mat_.isContractibleOn_map_sequenceComplex _ _ _
    (fun k => eqToHom (stackTop_obj R (k + 1)) ≫ back R k ≫ eqToHom (stackTop_obj R k).symm)
    _ ?_ fun k => ?_
  · have e : f 0 ≫ back R 0 = 𝟙 _ :=
      WideSubcategory.hom_ext _ ((congrArg (· ≫ _) (hfh 0)).trans h0)
    simp only [hf, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      reassoc_of% e, eqToHom_trans]
  · have e : back R k ≫ f k + f (k + 1) ≫ back R (k + 1) = 𝟙 _ :=
      WideSubcategory.hom_ext _ ((congrArg₂ (· + ·) (congrArg (_ ≫ ·) (hfh k))
        (congrArg (· ≫ _) (hfh (k + 1)))).trans (hs k))
    simp only [hf, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (back R k), ← Category.assoc (f (k + 1)), ← Preadditive.comp_add,
      ← Preadditive.add_comp, e, Category.id_comp, eqToHom_trans, eqToHom_refl]

end TwoStrand

variable (R : Type) [CommRing R]

/-- The complex is zero in positive degrees. -/
theorem isZero_twoStrandProjector {p : ℤ} (hp : 0 < p) :
    IsZero ((twoStrandProjector R).X p) := by
  refine (IsZero.iff_id_eq_zero _).2 (funext fun k => ?_)
  have hk : (k.1 : ℤ) = -p := k.2
  omega

/-- The strands are in degree `0`, all other summands turn back. -/
theorem exists_identity_twoStrandProjector :
    ∃ z : ((twoStrandProjector R).X 0).ι, (((twoStrandProjector R).X 0).X z).shift = 0 ∧
      IsIdentityTangle (((twoStrandProjector R).X 0).X z) ∧
      ∀ y : Σ p, ((twoStrandProjector R).X p).ι, y ≠ ⟨0, z⟩ →
        HasTurnback (((twoStrandProjector R).X y.1).X y.2).smoothing.toDiagram := by
  refine ⟨⟨0, by simp⟩, rfl, ⟨Smoothing.toDiagram_ofDiagram _, Smoothing.loopCount_ofDiagram _⟩,
    fun ⟨p, ⟨k, hk⟩⟩ hy => ?_⟩
  cases k with
  | zero =>
    obtain rfl : p = 0 := by simpa using hk.symm
    exact absurd rfl hy
  | succ k =>
    change HasTurnback (ShiftedDotted.of R turn (2 * (k : ℤ) + 1)).smoothing.toDiagram
    rw [ShiftedDotted.smoothing_of, Smoothing.toDiagram_ofDiagram]
    decide

/-- **`1 → e{1} → e{3} → ⋯` is a categorified projector on two strands.** -/
theorem isCategorifiedProjector_twoStrandProjector :
    IsCategorifiedProjector (Or.inr rfl) (twoStrandProjector R) := by
  obtain ⟨B, hB, -, -⟩ := exists_isCategorifiedProjector_chain R 2
  refine isCategorifiedProjector_of_cap_cup (B := B) _ (fun _ => isZero_twoStrandProjector R)
    hB.isZero_of_pos (exists_identity_twoStrandProjector R) hB.exists_identity_zero
    (fun i h => ?_) hB.cup_contractible (inferInstanceAs (Subsingleton (Mat_.SequenceIndex 0)))
    fun ⟨p, ⟨k, hk⟩⟩ hp => ⟨fun _ => ?_, fun h => absurd h (by simp)⟩
  · obtain rfl : i = 0 := by omega
    obtain ⟨col⟩ := nonempty_stackComplex_diagramComplex_top (Or.inr rfl) capArc
      (twoStrandProjector R) (boundedAbove_diagramComplex R _ _)
      ⟨0, fun _ => isZero_twoStrandProjector R⟩
    exact ((isContractibleOn_stackTop R).of_homotopyEquiv
      (HomotopyEquiv.ofIso col.symm)).nonempty_homotopy
  · cases k with
    | zero => exact le_refl (0 : ℤ)
    | succ k =>
      change (0 : ℤ) ≤ 2 * (k : ℤ) + 1
      omega

/-- **It is the projector on two strands.** -/
theorem nonempty_homotopyEquiv_categorifiedProjector_two :
    Nonempty (HomotopyEquiv (twoStrandProjector R)
      (categorifiedProjector R (c := ComplexShape.down ℤ) (Or.inr rfl) 2)) :=
  (isCategorifiedProjector_twoStrandProjector R).nonempty_homotopyEquiv
    (isCategorifiedProjector_categorifiedProjector R _ 2)

/-- The summand in the degree `-(k + 1)` is the turnback shifted by `2 k + 1`. -/
theorem summand_twoStrandProjector (k : ℕ) (p : ℤ) (z : ((twoStrandProjector R).X p).ι)
    (hp : p = -(k + 1)) :
    ((twoStrandProjector R).X p).X z = ShiftedDotted.of R turn (2 * k + 1) := by
  obtain ⟨z, hz⟩ := z
  obtain rfl : z = k + 1 := by omega
  rfl

end BarNatan

end
