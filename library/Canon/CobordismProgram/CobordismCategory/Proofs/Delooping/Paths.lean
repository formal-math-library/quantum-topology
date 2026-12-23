import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Homotopic
import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.NullLevels
import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Squash
import Canon.CobordismProgram.CobordismCategory.Proofs.Stages.Scan
import Canon.CobordismProgram.Stabilisation.Proofs.LoopInduction

/-!
# Paths from the empty member to members bounded below

The paths of null members from the empty member to a member bounded below are the fibre over the
empty member of the start of paths ending at members bounded below.  They are weakly equivalent
to the loops at the empty member, as the ends slide up to infinity.  A member below a height gives
such a path, coming up from below, which closed up by sliding is scanning up to a change of
speed.

## Main definitions

* `CobordismProgram.Delooping.lowerPaths`: the paths.
* `CobordismProgram.Delooping.belowPath`: the paths of members below a height.

## Main results

* `CobordismProgram.Delooping.isPullback_lowerPaths`
* `CobordismProgram.Delooping.isWeakEquivalence_closeUpHom`
* `CobordismProgram.Delooping.isWeakEquivalence_scan_of_belowPath`: scanning is a weak equivalence
  onto the loops once the paths of members below a height are one.
-/

open CategoryTheory Limits Simplicial Opposite Set Filter CobordismProgram.Submanifolds
open CobordismProgram.Stages (scan axis isMember_scan_confined isMember_scan_smul_confined)
open Canon (TopologicalSimplex)
open scoped Topology unitInterval

noncomputable section

namespace CobordismProgram.Delooping

variable {N : ℕ} {D : FieldKind (EuclideanSpace ℝ (Fin N))} {i : Fin N} {d : ℕ}
  {P : Type} [TopologicalSpace P]

/-- Families of confined paths which start at the empty member consist of members joined to it. -/
theorem isMember_null_of_path {v : P → I → Member D}
    (hv : (confinedClass D d ((i : ℕ) + 1)).IsMember fun p : P × I => v p.1 p.2)
    (h₀ : ∀ x, v x 0 = emptyMember D) :
    (nullClass D i d).IsMember fun p : P × I => v p.1 p.2 :=
  ⟨hv, fun p => ⟨fun u => v p.1 (p.2 * σ u),
    FamilyClass.comp _ hv (⟨fun u => (p.1, p.2 * σ u), by fun_prop⟩ : C(I, P × I)),
    by simp, by simp [h₀]⟩⟩

/-- The empty family is in the lower class. -/
theorem isMember_lowerClass_empty :
    (lowerClass D i d).IsMember fun _ : P => emptyMember D :=
  ⟨isMember_confinedClass_empty, fun _ _ => ⟨0, Eventually.of_forall fun _ e he _ => by
    simp [carrier_emptyMember] at he⟩⟩

/-- Confined families are in the lower class. -/
theorem isMember_lower_of_confined {v : P → Member D}
    (hv : (confinedClass D d (i : ℕ)).IsMember v) : (lowerClass D i d).IsMember v :=
  ⟨⟨hv.1, hv.2.mono (Nat.le_succ _)⟩, hv.2.isBoundedBelow⟩

variable (D i d)

/-- The paths of members joined to the empty one which start there and end at members bounded
below. -/
def lowerPaths : FamilyClass (I → Member D) :=
  ((nullClass D i d).pathsTo (lowerClass D i d)).sub fun γ => γ 0 = emptyMember D

/-- The empty member as a vertex of the members joined to it. -/
def emptyVertex : Δ[0] ⟶ (nullClass D i d).space :=
  SSet.yonedaEquiv.symm ⟨fun _ => emptyMember D, isMember_null_of_lower isMember_lowerClass_empty⟩

/-- The paths from the empty member are the fibre of the start over it. -/
theorem isPullback_lowerPaths :
    IsPullback
      (FamilyClass.inclHom (F := lowerPaths D i d)
        (G := (nullClass D i d).pathsTo (lowerClass D i d)) fun _ hv => hv.1)
      (SSet.stdSimplex.isTerminalObj₀.from _)
      ((nullClass D i d).startHom (lowerClass D i d)) (emptyVertex D i d) := by
  have hb : ∀ L (y : (Δ[0] : SSet.{0}).obj L) s,
      ((emptyVertex D i d).app L y).1 s = emptyMember D := fun _ _ _ => rfl
  refine IsPullback.of_forall_isPullback_app fun L => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, fun x y h => Subtype.ext (congrArg (fun z => z.1) h.1), fun γ y h => ?_⟩
  · ext x
    exact Subtype.ext (funext fun s => (x.2.2 s).trans (hb L _ s).symm)
  · exact ⟨⟨γ.1, γ.2, fun s => (congrFun (congrArg Subtype.val h) s).trans (hb L y s)⟩,
      Subtype.ext rfl, SSet.stdSimplex.objEquiv.injective
        (SimplexCategory.isTerminalZero.hom_ext _ _)⟩

/-- The loops at the empty member among the paths. -/
def loopToLowerPaths :
    ((confinedClass D d ((i : ℕ) + 1)).loop (emptyMember D)).space ⟶ (lowerPaths D i d).space :=
  FamilyClass.inclHom fun v hv => ⟨⟨isMember_null_of_path hv.1.1 hv.1.2, by
    rw [funext hv.2]
    exact isMember_lowerClass_empty⟩, hv.1.2⟩

variable {D d}

open Classical in
/-- The path followed by the slide of its end, as a function of a real time. -/
def slideExtend (γ : I → Member D) (s : ℝ) : Member D :=
  if s ≤ 1 then γ (projIcc 0 1 zero_le_one s)
  else slideUp i (projIcc 0 1 zero_le_one (s - 1)) (γ 1)

/-- The path closed up by sliding its end, with the fraction `a` of the slide left out. -/
def closeUp (a : I) (γ : I → Member D) (t : I) : Member D :=
  slideExtend i γ ((2 - (a : ℝ)) * t)

variable {i}

/-- After time one the extended slide slides up the end. -/
theorem slideExtend_of_one_le {γ : I → Member D} {s : ℝ} (hs : 1 ≤ s) :
    slideExtend i γ s = slideUp i (projIcc 0 1 zero_le_one (s - 1)) (γ 1) := by
  rcases hs.lt_or_eq with h | h
  · exact if_neg h.not_ge
  · subst h
    simp [slideExtend, slideUp_zero]

/-- Extended slides of confined families are confined. -/
theorem isMember_slideExtend {v : P → I → Member D}
    (hv : (confinedClass D d ((i : ℕ) + 1)).IsMember fun p : P × I => v p.1 p.2)
    (h₁ : (lowerClass D i d).IsMember fun x => v x 1) :
    (confinedClass D d ((i : ℕ) + 1)).IsMember
      fun p : P × ℝ => slideExtend i (v p.1) p.2 := by
  refine FamilyClass.glue _
    (fun b : Bool => if b then (Prod.snd ⁻¹' Iic 1 : Set (P × ℝ)) else Prod.snd ⁻¹' Ici 1)
    (fun b => ?_) (fun p => ?_) (fun b => ?_)
  · cases b
    exacts [isClosed_le continuous_const continuous_snd, isClosed_le continuous_snd
        continuous_const]
  · rcases le_total p.2 1 with h | h
    exacts [⟨true, h⟩, ⟨false, h⟩]
  · cases b
    · let φ : C((Prod.snd ⁻¹' Ici 1 : Set (P × ℝ)), P × I) :=
        ⟨fun p => (p.1.1, projIcc 0 1 zero_le_one (p.1.2 - 1)), by fun_prop⟩
      have h := FamilyClass.comp _ (isMember_slideUp (Nat.lt_succ_self (i : ℕ)) h₁.1 h₁.2) φ
      convert h using 1
      · rfl
      · exact funext fun p => slideExtend_of_one_le p.2
    · let φ : C((Prod.snd ⁻¹' Iic 1 : Set (P × ℝ)), P × I) :=
        ⟨fun p => (p.1.1, projIcc 0 1 zero_le_one p.1.2), by fun_prop⟩
      convert FamilyClass.comp _ hv φ using 1
      · rfl
      · exact funext fun p => if_pos p.2

/-- A closed-up path starts where the path starts. -/
theorem closeUp_zero_time (a : I) (γ : I → Member D) : closeUp i a γ 0 = γ 0 := by
  simp [closeUp, slideExtend]

/-- A closed-up path ends at the slid end. -/
theorem closeUp_end (a : I) (γ : I → Member D) : closeUp i a γ 1 = slideUp i (σ a) (γ 1) := by
  rw [closeUp, slideExtend_of_one_le (by simp; linarith [a.2.2])]
  congr 1
  refine (congrArg _ ?_).trans (projIcc_val zero_le_one (σ a))
  simp
  ring

/-- With parameter one closing up changes nothing. -/
theorem closeUp_one (γ : I → Member D) : closeUp i 1 γ = γ := by
  funext t
  norm_num [closeUp, slideExtend, t.2.2, projIcc_val]

variable {v : P → I → Member D}

/-- Closed-up paths of confined families are confined. -/
theorem isMember_confined_closeUp (hv : (lowerPaths D i d).IsMember v) :
    (confinedClass D d ((i : ℕ) + 1)).IsMember
      fun p : (P × I) × I => closeUp i p.1.2 (v p.1.1) p.2 :=
  FamilyClass.comp _ (isMember_slideExtend hv.1.1.1 hv.1.2)
    (⟨fun p => (p.1.1, (2 - (p.1.2 : ℝ)) * p.2), by fun_prop⟩ : C((P × I) × I, P × ℝ))

/-- Closing up is a homotopy of lower paths. -/
theorem isMember_closeUp (hv : (lowerPaths D i d).IsMember v) :
    (lowerPaths D i d).IsMember fun p : P × I => closeUp i p.2 (v p.1) := by
  have h₀ : ∀ p : P × I, closeUp i p.2 (v p.1) 0 = emptyMember D := fun p =>
    (closeUp_zero_time _ _).trans (hv.2 p.1)
  refine ⟨⟨isMember_null_of_path (isMember_confined_closeUp hv) h₀, ?_⟩, h₀⟩
  simp only [closeUp_end]
  let φ : C(P × I, P × I) := ⟨fun p => (p.1, σ p.2), by fun_prop⟩
  exact ⟨FamilyClass.comp _ (isMember_slideUp (Nat.lt_succ_self _) hv.1.2.1 hv.1.2.2) φ,
    (isBoundedBelow_slideUp hv.1.2.2).comp φ⟩

/-- Fully closed-up paths are loops. -/
theorem isMember_loop_closeUp (hv : (lowerPaths D i d).IsMember v) :
    ((confinedClass D d ((i : ℕ) + 1)).loop (emptyMember D)).IsMember
      fun x => closeUp i 0 (v x) :=
  ⟨⟨FamilyClass.comp _ (isMember_confined_closeUp hv)
      (⟨fun p => ((p.1, 0), p.2), by fun_prop⟩ : C(P × I, (P × I) × I)),
    fun x => (closeUp_zero_time _ _).trans (hv.2 x)⟩,
    fun x => by
      show closeUp i 0 (v x) 1 = _
      rw [closeUp_end, unitInterval.symm_zero, slideUp_one]⟩

variable (D i d)

/-- Closing up paths by sliding their ends. -/
def closeUpHom :
    (lowerPaths D i d).space ⟶ ((confinedClass D d ((i : ℕ) + 1)).loop (emptyMember D)).space :=
  FamilyClass.pushHom _ _ (closeUp i 0) fun _ hv => isMember_loop_closeUp hv

variable {D i d}

/-- Loops are lower paths. -/
theorem isMember_lowerPaths_of_loop
    (hv : ((confinedClass D d ((i : ℕ) + 1)).loop (emptyMember D)).IsMember v) :
    (lowerPaths D i d).IsMember v :=
  ⟨⟨isMember_null_of_path hv.1.1 hv.1.2, by
    rw [funext hv.2]
    exact isMember_lowerClass_empty⟩, hv.1.2⟩

variable (D i d)

/-- A loop closed up is homotopic to itself. -/
def loopHomotopy : SSet.Homotopy (loopToLowerPaths D i d ≫ closeUpHom D i d) (𝟙 _) :=
  FamilyClass.pushHomotopy (F := (confinedClass D d ((i : ℕ) + 1)).loop (emptyMember D))
    (G := (confinedClass D d ((i : ℕ) + 1)).loop (emptyMember D)) (f := closeUp i 0) (g := id)
    (fun _ hv => isMember_loop_closeUp (isMember_lowerPaths_of_loop hv)) (fun _ hv => hv)
    (fun γ a => closeUp i a γ)
    (fun {P} _ v hv => ⟨⟨isMember_confined_closeUp (isMember_lowerPaths_of_loop hv),
      fun p => (closeUp_zero_time _ _).trans (hv.1.2 p.1)⟩, fun p => by
        show closeUp i p.2 (v p.1) 1 = _
        rw [closeUp_end, hv.2, slideUp_emptyMember]⟩)
    (fun _ _ _ => rfl) (fun v _ x => closeUp_one (v x))

/-- A path closed up is homotopic to itself. -/
def pathHomotopy : SSet.Homotopy (closeUpHom D i d ≫ loopToLowerPaths D i d) (𝟙 _) :=
  FamilyClass.pushHomotopy (F := lowerPaths D i d) (G := lowerPaths D i d)
    (f := closeUp i 0) (g := id)
    (fun _ hv => FamilyClass.comp _ (isMember_closeUp hv)
      ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)))
    (fun _ hv => hv) (fun γ a => closeUp i a γ) (fun _ hv => isMember_closeUp hv)
    (fun _ _ _ => rfl) (fun v _ x => closeUp_one (v x))

/-- Closing up paths is a weak equivalence. -/
theorem isWeakEquivalence_closeUpHom : Canon.IsWeakEquivalence (closeUpHom D i d) :=
  .of_homotopy_inverse _ _ (pathHomotopy D i d) (loopHomotopy D i d)

/-- The weight of the speed of a path coming up to a member and sliding on. -/
def pathSpeed : C(I, ℝ) := ⟨fun u => max (u : ℝ) (1 - u) / 2, by fun_prop⟩

/-- The speed of a path is positive. -/
theorem pathSpeed_pos (u : I) : 0 < pathSpeed u := by
  show 0 < max (u : ℝ) (1 - u) / 2
  linarith [le_max_left (u : ℝ) (1 - u), le_max_right (u : ℝ) (1 - u)]

variable {D d}

/-- The path coming up to a member from below. -/
def comeUp (t : I) (μ : Member D) : Member D :=
  scan (pathSpeed (projIcc 0 1 zero_le_one ((t : ℝ) / 2)) • axis i)
    (projIcc 0 1 zero_le_one ((t : ℝ) / 2)) μ

variable {i}

/-- A member comes up from the empty one. -/
theorem comeUp_zero (μ : Member D) : comeUp i 0 μ = emptyMember D := by
  simp [comeUp, Stages.scan_zero]

/-- A member comes up to itself. -/
theorem comeUp_one (μ : Member D) : comeUp i 1 μ = μ := by
  have h : (projIcc 0 1 zero_le_one (((1 : I) : ℝ) / 2) : ℝ) = 1 / 2 := by
    norm_num [projIcc]
  rw [comeUp, scan, h, if_pos (by norm_num)]
  norm_num [Stages.speed, translate_zero]

/-- Before the end the member is below by `(1 - t) / t`. -/
theorem comeUp_of_pos {t : I} (ht : 0 < (t : ℝ)) (μ : Member D) :
    comeUp i t μ = translate (-((1 - (t : ℝ)) / t) • axis i) μ := by
  have h : (projIcc 0 1 zero_le_one ((t : ℝ) / 2) : ℝ) = t / 2 := by
    rw [projIcc_of_mem _ ⟨by linarith, by linarith [t.2.2]⟩]
  rw [comeUp, scan, if_pos (by rw [h]; exact ⟨by linarith, by linarith [t.2.2]⟩), smul_smul]
  congr 2
  show Stages.speed _ * (max _ _ / 2) = _
  rw [h, max_eq_right (by linarith [t.2.2]), Stages.speed]
  have : (1 : ℝ) - t / 2 ≠ 0 := by linarith [t.2.2]
  have : (2 : ℝ) - t ≠ 0 := by linarith [t.2.2]
  field_simp
  ring

/-- Closing up the path of a member is scanning with another speed. -/
theorem closeUp_comeUp (μ : Member D) (u : I) :
    closeUp i 0 (fun t => comeUp i t μ) u = scan (pathSpeed u • axis i) u μ := by
  rcases le_or_gt (u : ℝ) (1 / 2) with h | h
  · have hs : (2 - ((0 : I) : ℝ)) * u = 2 * u := by simp
    rw [closeUp, hs, slideExtend, if_pos (by linarith)]
    show comeUp i _ μ = _
    rw [comeUp, projIcc_of_mem _ (⟨by linarith [u.2.1], by linarith⟩ : 2 * (u : ℝ) ∈ Icc (0 : ℝ) 1)]
    simp only [mul_div_cancel_left₀ (u : ℝ) two_ne_zero, projIcc_val]
  · have hs : (2 - ((0 : I) : ℝ)) * u = 2 * u := by simp
    rw [closeUp, hs, slideExtend_of_one_le (by linarith)]
    show slideUp i _ (comeUp i 1 μ) = _
    rw [comeUp_one, slideUp, slideDistance,
      projIcc_of_mem _ (⟨by linarith, by linarith [u.2.2]⟩ : 2 * (u : ℝ) - 1 ∈ Icc (0 : ℝ) 1)]
    rcases eq_or_lt_of_le u.2.2 with h1 | h1
    · rw [if_neg (by simp [h1]; norm_num), scan, if_neg fun h' => h'.2.ne h1]
    · rw [if_pos (by show 2 * (u : ℝ) - 1 < 1; linarith), scan,
        if_pos ⟨by linarith, h1⟩, smul_smul]
      congr 2
      show (2 * (u : ℝ) - 1) / (1 - (2 * u - 1)) = Stages.speed u * (max _ _ / 2)
      rw [max_eq_left (by linarith), Stages.speed]
      have : (1 : ℝ) - u ≠ 0 := by linarith
      have : (u : ℝ) ≠ 0 := by linarith
      rw [show (1 : ℝ) - (2 * u - 1) = 2 * (1 - u) by ring]
      field_simp

/-- Coming up gives lower paths. -/
theorem isMember_comeUp {v : P → Member D} (hv : (confinedClass D d (i : ℕ)).IsMember v) :
    (lowerPaths D i d).IsMember fun x t => comeUp i t (v x) := by
  have h := FamilyClass.comp _ (isMember_scan_smul_confined i (pathSpeed.comp ContinuousMap.snd)
    (fun p => pathSpeed_pos p.2) hv)
    (⟨fun p => (p.1, projIcc 0 1 zero_le_one ((p.2 : ℝ) / 2)), by fun_prop⟩ : C(P × I, P × I))
  refine ⟨⟨isMember_null_of_path (v := fun x t => comeUp i t (v x)) h fun x => comeUp_zero _,
    ?_⟩, fun x => comeUp_zero _⟩
  simp only [comeUp_one]
  exact isMember_lower_of_confined hv

variable (D i d)

/-- The paths coming up to the members below a height. -/
def belowPath (a : ℝ) : (belowClass D i d a).space ⟶ (lowerPaths D i d).space :=
  FamilyClass.pushHom _ _ (fun μ t => comeUp i t μ) fun _ hv => isMember_comeUp hv.1

/-- Scanning is a weak equivalence onto the loops if the paths coming up to the members below a
height are one onto the paths to members bounded below. -/
theorem isWeakEquivalence_scan_of_belowPath (a : ℝ)
    (h : Canon.IsWeakEquivalence (belowPath D i d a)) :
    Canon.IsWeakEquivalence ((confinedClass D d (i : ℕ)).pushHom
      ((confinedClass D d ((i : ℕ) + 1)).loop (emptyMember D)) (fun μ u => scan (axis i) u μ)
      fun _ hv => ⟨⟨isMember_scan_confined i hv, fun _ => Stages.scan_zero _ _⟩,
        fun _ => Stages.scan_one _ _⟩) := by
  refine (Canon.IsWeakEquivalence.comp_iff_right (isWeakEquivalence_below_confined D i d a)).1 ?_
  refine (isWeakEquivalence_iff_of_homotopy ?_).1
    (h.comp (isWeakEquivalence_closeUpHom D i d))
  refine FamilyClass.pushHomotopy (F := belowClass D i d a)
    (G := (confinedClass D d ((i : ℕ) + 1)).loop (emptyMember D))
    (f := fun μ => closeUp i 0 fun t => comeUp i t μ) (g := fun μ u => scan (axis i) u μ)
    (fun _ hv => isMember_loop_closeUp (isMember_comeUp hv.1))
    (fun _ hv => ⟨⟨isMember_scan_confined i hv.1, fun _ => Stages.scan_zero _ _⟩,
      fun _ => Stages.scan_one _ _⟩)
    (fun μ b u => scan (((1 - (b : ℝ)) * pathSpeed u + b) • axis i) u μ) (fun {P} _ v hv => ?_)
    (fun v _ x => funext fun u => by simp [closeUp_comeUp])
    (fun v _ x => funext fun u => by simp)
  have hpos : ∀ p : (P × I) × I, 0 < (1 - (p.1.2 : ℝ)) * pathSpeed p.2 + p.1.2 := fun p => by
    rcases eq_or_lt_of_le p.1.2.2.1 with h | h
    · simp [← h, pathSpeed_pos]
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.2 p.1.2.2.2) (pathSpeed_pos p.2).le) h
  exact ⟨⟨isMember_scan_smul_confined i
    ⟨fun p : (P × I) × I => (1 - (p.1.2 : ℝ)) * pathSpeed p.2 + (p.1.2 : ℝ), by fun_prop⟩ hpos
    (FamilyClass.comp _ hv.1 (ContinuousMap.fst : C(P × I, P))),
    fun _ => Stages.scan_zero _ _⟩, fun _ => Stages.scan_one _ _⟩

end CobordismProgram.Delooping
