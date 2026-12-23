/-
Fermion loops beside a coloured link and a surgery link of space.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Defs
import Canon.Other.Proofs.Lemmas.Knot.BlowUpDiagram
import Canon.Other.Proofs.Lemmas.Knot.LinkingMatrixSymm
import Canon.Other.Proofs.Lemmas.Skein.Slide.SublinkThread

/-!
# Fermion loops beside a surgery link

Let `R` be a framed link in space coloured by polynomials of given parities and `F` one coloured by
the Kirby colour.  Loops coloured by the fermion beside them split the bracket by the parities of
the components of `F`: each part is the bracket without the loops times the signs of the loops.
Parts with parities that are not admissible are zero.

## Main definitions

* `Canon.SpinModular.loopParity`: the exponent of the sign of a fermion loop.

## Main results

* `Canon.SpinModular.IsSpinRoot.threadValue_fermionLoops`
* `Canon.SpinModular.IsSpinRoot.threadValue_eq_zero_of_not_isAdmissibleBeside`
-/

noncomputable section

open Polynomial Function
open scoped Manifold

namespace Canon.SpinModular

open Canon.Skein Canon.Skein.SpaceBracket

variable {F R K : SpatialFramedLink}

/-- The entries of linking matrices off the diagonal depend on the two curves only. -/
theorem linkingMatrix_eq_of_curve_eq {G G' : SpatialFramedLink} {c d : Fin G.numComponents}
    {c' d' : Fin G'.numComponents} (hne : c ≠ d) (hne' : c' ≠ d')
    (hc : G.curve c = G'.curve c') (hd : G.curve d = G'.curve d') :
    G.linkingMatrix c d = G'.linkingMatrix c' d' := by
  rw [show G.linkingMatrix c d = G.toLink.linkingNumber hne from dif_neg hne,
    show G'.linkingMatrix c' d' = G'.toLink.linkingNumber hne' from dif_neg hne']
  show round (gaussLinkingIntegral (G.curve c) (G.curve d)) = _
  rw [hc, hd]
  rfl

/-- The first components differ from the others. -/
theorem castAdd_ne_natAdd {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd m j := fun h => by
  have := congrArg Fin.val h
  have := i.isLt
  simp at *
  omega

/-- The linking of loops with the components is the Gauss integral of the curves. -/
theorem loopLinking_cast (h : K.IsApart F) (i : Fin K.numComponents) (j : Fin F.numComponents) :
    (loopLinking h i j : ℝ) = gaussLinkingIntegral (K.curve i) (F.curve j) := by
  have hne := castAdd_ne_natAdd (n := F.numComponents) i j
  rw [loopLinking, show (K.join F h).linkingMatrix (Fin.castAdd F.numComponents i)
      (Fin.natAdd K.numComponents j) = (K.join F h).toLink.linkingNumber hne from dif_neg hne]
  refine (linkingNumber_cast ((K.join F h).toLink.areDisjointLoops hne)).trans ?_
  show gaussLinkingIntegral ((K.join F h).curve (Fin.castAdd F.numComponents i))
    ((K.join F h).curve (Fin.natAdd K.numComponents j)) = _
  rw [SpatialFramedLink.join_curve_left, SpatialFramedLink.join_curve_right]

/-- The exponent of the sign of the fermion loop `c` beside components of parities `u` and `e`. -/
def loopParity (hKF : K.IsApart F) (hRK : R.IsApart K) (u : Fin F.numComponents → ZMod 2)
    (e : Fin R.numComponents → ZMod 2) (c : Fin K.numComponents) : ZMod 2 :=
  (K.framingNumber c : ZMod 2) + ∑ j, (loopLinking hKF c j : ZMod 2) * u j +
    ∑ j, (loopLinking hRK j c : ZMod 2) * e j

variable {a : ℂˣ} {r : ℕ}

/-- Parities of joined colours. -/
theorem hasParity_append {m n : ℕ} {e : Fin m → ZMod 2} {d : Fin n → ZMod 2} {P : Fin m → ℂ[X]}
    {Q : Fin n → ℂ[X]} (hP : ∀ c, HasParity (e c) (P c)) (hQ : ∀ c, HasParity (d c) (Q c))
    (c : Fin (m + n)) : HasParity (Fin.append e d c) (Fin.append P Q c) := by
  induction c using Fin.addCases with
  | left i => simpa only [Fin.append_left] using hP i
  | right i => simpa only [Fin.append_right] using hQ i

open Classical in
/-- A link coloured by the Kirby colour beside coloured components is summed over the parities. -/
theorem threadValue_kirby_eq_sum (h : R.IsApart F) (P : Fin R.numComponents → ℂ[X]) :
    threadValue a (R.join F h).toFramedLink
        (Fin.append P fun _ => levelKirbyColour a (2 * r) :
          Fin (R.numComponents + F.numComponents) → ℂ[X]) =
      ∑ u : Fin F.numComponents → ZMod 2, threadValue a (R.join F h).toFramedLink
        (Fin.append P fun i => spinKirbyColour a r (u i) :
          Fin (R.numComponents + F.numComponents) → ℂ[X]) := by
  let w : Fin (R.numComponents + F.numComponents) → ZMod 2 → ℂ :=
    Fin.append (fun _ d => if d = 0 then 1 else 0) fun _ _ => 1
  let Q : Fin (R.numComponents + F.numComponents) → ZMod 2 → ℂ[X] :=
    Fin.append (fun x _ => P x) fun _ d => spinKirbyColour a r d
  have e : (Fin.append P fun _ => levelKirbyColour a (2 * r) :
      Fin (R.numComponents + F.numComponents) → ℂ[X]) = fun c => ∑ d, w c d • Q c d :=
    funext fun c => by
      induction c using Fin.addCases with
      | left i => simp [w, Q]
      | right i => simp [w, Q, levelKirbyColour_eq_sum_spinKirbyColour]
  refine ((congrArg (threadValue a (R.join F h).toFramedLink) e).trans
    (threadValue_sum a (R.join F h).toFramedLink w Q)).trans ?_
  refine (Fintype.sum_of_injective
    (fun u : Fin F.numComponents → ZMod 2 =>
      (Fin.append (fun _ : Fin R.numComponents => 0) u : Fin (R.join F h).numComponents → ZMod 2))
    (fun u u' hu => funext fun i => ?_) _ _ (fun f hf => ?_) fun u => ?_).symm
  · simpa using congrFun hu (Fin.natAdd R.numComponents i)
  · obtain ⟨x, hx⟩ : ∃ x : Fin R.numComponents, f (Fin.castAdd F.numComponents x) ≠ 0 := by
      by_contra! hcon
      exact hf ⟨fun i => f (Fin.natAdd R.numComponents i), funext fun c => by
        induction c using Fin.addCases with
        | left i => simp [hcon i]
        | right i => simp⟩
    exact mul_eq_zero_of_left
      (Finset.prod_eq_zero (Finset.mem_univ (Fin.castAdd F.numComponents x)) (by simp [w, hx])) _
  · refine (congrArg₂ (· * ·) ?_ ?_).trans (one_mul _) |>.symm
    · refine Finset.prod_eq_one fun c _ => ?_
      change Fin (R.numComponents + F.numComponents) at c
      induction c using Fin.addCases <;> simp [w]
    · refine congrArg (threadValue a (R.join F h).toFramedLink) (funext fun c => ?_)
      change Fin (R.numComponents + F.numComponents) at c
      induction c using Fin.addCases <;> simp [Q]

namespace IsSpinRoot

variable (ha : IsSpinRoot r a)
include ha

/-- Fermion loops split the bracket by the parities of the components of the surgery link. -/
theorem threadValue_fermionLoops (hRF : R.IsApart F) (hRK : R.IsApart K) (hKF : K.IsApart F)
    (h : (R.join K hRK).IsApart F) {e : Fin R.numComponents → ZMod 2}
    {P : Fin R.numComponents → ℂ[X]} (hP : ∀ c, HasParity (e c) (P c))
    (S : Finset (Fin K.numComponents)) :
    threadValue a ((R.join K hRK).join F h).toFramedLink
        (Fin.append (Fin.append P fun c => if c ∈ S then fermionColour r else 1)
            fun _ => levelKirbyColour a (2 * r) :
          Fin (R.numComponents + K.numComponents + F.numComponents) → ℂ[X]) =
      ∑ u : Fin F.numComponents → ZMod 2,
        (∏ c ∈ S, paritySign (loopParity hKF hRK u e c)) *
          threadValue a (R.join F hRF).toFramedLink
            (Fin.append P fun i => spinKirbyColour a r (u i) :
              Fin (R.numComponents + F.numComponents) → ℂ[X]) := by
  refine (threadValue_kirby_eq_sum (R := R.join K hRK) h _).trans
    (Finset.sum_congr rfl fun u _ => ?_)
  set G := (R.join K hRK).join F h with hG
  let cK : Fin K.numComponents ↪ Fin (R.numComponents + K.numComponents + F.numComponents) :=
    ⟨fun c => Fin.castAdd F.numComponents (Fin.natAdd R.numComponents c),
      fun c c' hcc => Fin.natAdd_injective _ _ (Fin.castAdd_injective _ _ hcc)⟩
  let E : Fin (R.numComponents + K.numComponents + F.numComponents) → ZMod 2 :=
    Fin.append (Fin.append e fun _ => 0) u
  let Q : Fin (R.numComponents + K.numComponents + F.numComponents) → ℂ[X] :=
    Fin.append (Fin.append P fun _ => 1) fun i => spinKirbyColour a r (u i)
  have hQ : ∀ c, HasParity (E c) (Q c) := hasParity_append
    (hasParity_append hP fun _ => hasParity_one) fun i => hasParity_spinKirbyColour a r (u i)
  have hmul := ha.threadValue_fermion_mul_set G (S.map cK) (e := E) (P := Q) hQ
  refine Eq.trans (congrArg (threadValue a G.toFramedLink) (funext fun c => ?_))
    (hmul.trans ?_)
  · revert c
    show ∀ c : Fin (R.numComponents + K.numComponents + F.numComponents), _
    refine Fin.addCases (fun c => ?_) fun i => ?_
    · induction c using Fin.addCases with
      | left j =>
        refine (Fin.append_left _ _ _).trans ((Fin.append_left P _ j).trans ?_)
        rw [if_neg, one_mul]
        · exact ((Fin.append_left (Fin.append P fun _ => 1) _ _).trans
            (Fin.append_left P _ j)).symm
        · intro hm
          obtain ⟨c, -, hc⟩ := Finset.mem_map.1 hm
          exact castAdd_ne_natAdd j c (Fin.castAdd_injective _ _ hc).symm
      | right j =>
        refine (Fin.append_left _ _ _).trans ((Fin.append_right P _ j).trans ?_)
        rw [show Q (Fin.castAdd F.numComponents (Fin.natAdd R.numComponents j)) = 1 from
          (Fin.append_left (Fin.append P fun _ => 1) _ _).trans (Fin.append_right P _ j), mul_one]
        rcases Classical.em (j ∈ S) with hj | hj
        · exact (if_pos hj).trans (if_pos (Finset.mem_map_of_mem cK hj)).symm
        · exact (if_neg hj).trans (if_neg fun hm => hj ((Finset.mem_map' cK).1 hm)).symm
    · refine (Fin.append_right _ _ i).trans ?_
      rw [if_neg, one_mul]
      · exact (Fin.append_right (Fin.append P fun _ : Fin K.numComponents => (1 : ℂ[X]))
          (fun i => spinKirbyColour a r (u i)) i).symm
      · intro hm
        obtain ⟨c, -, hc⟩ := Finset.mem_map.1 hm
        exact castAdd_ne_natAdd _ i hc
  · erw [Finset.prod_map]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun c _ => congrArg paritySign ?_) ?_
    · have hsum : ∀ f : Fin (R.numComponents + K.numComponents + F.numComponents) → ZMod 2,
          ∑ x, f x * E x = (∑ j, f (Fin.castAdd F.numComponents (Fin.castAdd K.numComponents j)) *
            e j) + ∑ i, f (Fin.natAdd _ i) * u i := fun f => by
        rw [Fin.sum_univ_add, Fin.sum_univ_add]
        simp [E]
      refine (congrArg₂ (· + ·) (congrArg (fun n : ℤ => (n : ZMod 2))
        (show G.framingNumber (cK c) = K.framingNumber c from ?_))
        (hsum fun x => (G.linkingMatrix x (cK c) : ZMod 2))).trans ?_
      · exact (SpatialFramedLink.framingNumber_join_left h _).trans
          (SpatialFramedLink.framingNumber_join_right hRK c)
      · have h1 : ∀ j, G.linkingMatrix
            (Fin.castAdd F.numComponents (Fin.castAdd K.numComponents j)) (cK c) =
              loopLinking hRK j c := fun j => by
          refine linkingMatrix_eq_of_curve_eq
            (fun hh => castAdd_ne_natAdd j c (Fin.castAdd_injective _ _ hh))
            (castAdd_ne_natAdd j c) ?_ ?_
          · exact (SpatialFramedLink.join_curve_left h _).trans
              ((SpatialFramedLink.join_curve_left hRK j).trans
                (SpatialFramedLink.join_curve_left hRK j).symm)
          · exact (SpatialFramedLink.join_curve_left h _).trans
              ((SpatialFramedLink.join_curve_right hRK c).trans
                (SpatialFramedLink.join_curve_right hRK c).symm)
        have h2 : ∀ i, G.linkingMatrix (Fin.natAdd _ i) (cK c) = loopLinking hKF c i := fun i => by
          refine (G.isSymm_linkingMatrix.apply _ _).symm.trans (linkingMatrix_eq_of_curve_eq
            (castAdd_ne_natAdd _ i) (castAdd_ne_natAdd c i) ?_ ?_)
          · exact (SpatialFramedLink.join_curve_left h _).trans
              ((SpatialFramedLink.join_curve_right hRK c).trans
                (SpatialFramedLink.join_curve_left hKF c).symm)
          · exact (SpatialFramedLink.join_curve_right h i).trans
              (SpatialFramedLink.join_curve_right hKF i).symm
        refine congrArg _ ((congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => congrArg
          (fun n : ℤ => (n : ZMod 2) * e j) (h1 j)) (Finset.sum_congr rfl fun i _ => congrArg
          (fun n : ℤ => (n : ZMod 2) * u i) (h2 i))).trans (add_comm _ _)) |>.trans ?_
        simp only [loopParity, add_assoc]
    · let ι₀ : Fin (R.numComponents + F.numComponents) ↪
          Fin (R.numComponents + K.numComponents + F.numComponents) :=
        ⟨Fin.append (fun j => Fin.castAdd F.numComponents (Fin.castAdd K.numComponents j))
          fun i => Fin.natAdd (R.numComponents + K.numComponents) i, fun x y hxy => by
            induction x using Fin.addCases <;> induction y using Fin.addCases <;>
              simp only [Fin.append_left, Fin.append_right] at hxy
            · exact congrArg _ (Fin.castAdd_injective _ _ (Fin.castAdd_injective _ _ hxy))
            · exact (castAdd_ne_natAdd _ _ hxy).elim
            · exact (castAdd_ne_natAdd _ _ hxy.symm).elim
            · exact congrArg _ (Fin.natAdd_injective _ _ hxy)⟩
      have hιl : ∀ j, ι₀ (Fin.castAdd F.numComponents j) =
          Fin.castAdd F.numComponents (Fin.castAdd K.numComponents j) := fun j =>
        Fin.append_left (fun j => Fin.castAdd F.numComponents (Fin.castAdd K.numComponents j))
          (fun i => Fin.natAdd (R.numComponents + K.numComponents) i) j
      have hιr : ∀ i, ι₀ (Fin.natAdd R.numComponents i) =
          Fin.natAdd (R.numComponents + K.numComponents) i := fun i =>
        Fin.append_right (fun j => Fin.castAdd F.numComponents (Fin.castAdd K.numComponents j))
          (fun i => Fin.natAdd (R.numComponents + K.numComponents) i) i
      let ι : Fin (R.numComponents + F.numComponents) ↪ Fin G.toFramedLink.numComponents := ι₀
      refine (threadValue_sublink a G.toFramedLink ι Q fun c hc => ?_).trans ?_
      · revert c
        show ∀ c : Fin (R.numComponents + K.numComponents + F.numComponents),
          c ∉ Set.range ι₀ → Q c = 1
        refine Fin.addCases (fun c hc => ?_) fun i hc => ?_
        · induction c using Fin.addCases with
          | left j => exact absurd ⟨Fin.castAdd _ j, hιl j⟩ hc
          | right j => simp [Q]
        · exact absurd ⟨Fin.natAdd _ i, hιr i⟩ hc
      · refine (spaceBracket_threadEach a _ _).symm.trans
          (Eq.trans ?_ (spaceBracket_threadEach a _ _))
        refine congrArg (spaceBracket a) ?_
        have hb : ∀ (x : Fin (R.numComponents + F.numComponents)) (t : ℝ),
            (R.join F hRF).toFramedLink.band x t = G.toFramedLink.band (ι x) t := fun x t => by
          show (⟨(R.join F hRF).curve x t, (R.join F hRF).framing x t⟩ :
            TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) =
              ⟨G.curve (ι x) t, G.framing (ι x) t⟩
          induction x using Fin.addCases with
          | left j =>
            rw [show (ι (Fin.castAdd _ j) : Fin (R.numComponents + K.numComponents +
              F.numComponents)) = Fin.castAdd F.numComponents (Fin.castAdd K.numComponents j)
              from hιl j]
            refine congrArg₂ (fun p v => (⟨p, v⟩ : TangentBundle (𝓡 3)
              (EuclideanSpace ℝ (Fin 3)))) (congrFun ?_ t) (congrFun ?_ t)
            · exact (SpatialFramedLink.join_curve_left hRF j).trans
                ((SpatialFramedLink.join_curve_left h _).trans
                  (SpatialFramedLink.join_curve_left hRK j)).symm
            · exact (SpatialFramedLink.join_framing_left hRF j).trans
                ((SpatialFramedLink.join_framing_left h _).trans
                  (SpatialFramedLink.join_framing_left hRK j)).symm
          | right i =>
            rw [show (ι (Fin.natAdd _ i) : Fin (R.numComponents + K.numComponents +
              F.numComponents)) = Fin.natAdd _ i from hιr i]
            refine congrArg₂ (fun p v => (⟨p, v⟩ : TangentBundle (𝓡 3)
              (EuclideanSpace ℝ (Fin 3)))) (congrFun ?_ t) (congrFun ?_ t)
            · exact (SpatialFramedLink.join_curve_right hRF i).trans
                (SpatialFramedLink.join_curve_right h i).symm
            · exact (SpatialFramedLink.join_framing_right hRF i).trans
                (SpatialFramedLink.join_framing_right h i).symm
        refine Eq.trans ?_ (SkeinModule.threadEach_of_band_eq (o := standardOrientation 3) (A := a)
          (K := G.toFramedLink.sublink ι) (K' := (R.join F hRF).toFramedLink) (Equiv.refl _)
          (fun _ => false) hb _).symm
        refine congrArg (SkeinModule.threadEach (standardOrientation 3) a _) (funext fun x => ?_)
        change Fin (R.numComponents + F.numComponents) at x
        induction x using Fin.addCases with
        | left j =>
          show (Fin.append (Fin.append P fun _ : Fin K.numComponents => (1 : ℂ[X]))
            fun i => spinKirbyColour a r (u i)) (ι₀ (Fin.castAdd F.numComponents j)) = _
          rw [hιl, Fin.append_left, Fin.append_left, Fin.addCases_left]
        | right i =>
          show (Fin.append (Fin.append P fun _ : Fin K.numComponents => (1 : ℂ[X]))
            fun i => spinKirbyColour a r (u i)) (ι₀ (Fin.natAdd R.numComponents i)) = _
          rw [hιr, Fin.append_right, Fin.addCases_right]

open Classical in
/-- A part with parities that are not admissible is zero. -/
theorem threadValue_eq_zero_of_not_isAdmissibleBeside (h : R.IsApart F)
    {e : Fin R.numComponents → ZMod 2} {P : Fin R.numComponents → ℂ[X]}
    (hP : ∀ c, HasParity (e c) (P c)) {u : Fin F.numComponents → ZMod 2}
    (hu : ¬ IsAdmissibleBeside h u e) :
    threadValue a (R.join F h).toFramedLink
      (Fin.append P fun i => spinKirbyColour a r (u i) :
        Fin (R.numComponents + F.numComponents) → ℂ[X]) = 0 := by
  obtain ⟨i, hi⟩ := not_forall.1 hu
  refine ha.threadValue_spinKirbyColour_eq_zero (R.join F h) (Fin.natAdd R.numComponents i)
    (e := (Fin.append e u : Fin (R.numComponents + F.numComponents) → ZMod 2))
    (hasParity_append hP fun i => hasParity_spinKirbyColour a r (u i)) (by simp) fun h0 => hi ?_
  refine Eq.trans ?_ h0
  rw [SpatialFramedLink.framingNumber_join_right, add_assoc]
  refine congrArg _ ((Eq.trans ?_ (Fin.sum_univ_add
    (fun x : Fin (R.numComponents + F.numComponents) =>
      ((R.join F h).linkingMatrix x (Fin.natAdd R.numComponents i) : ZMod 2) *
        Fin.append e u x)).symm))
  rw [add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
    (Finset.sum_congr rfl fun j _ => ?_)
  · simp only [Fin.append_left]
    rfl
  · simp only [Fin.append_right]
    rcases eq_or_ne j i with rfl | hne
    · rw [show F.linkingMatrix j j = F.framingNumber j from dif_pos rfl,
        show (R.join F h).linkingMatrix (Fin.natAdd R.numComponents j)
          (Fin.natAdd R.numComponents j) =
          (R.join F h).framingNumber (Fin.natAdd R.numComponents j) from dif_pos rfl,
        SpatialFramedLink.framingNumber_join_right]
    · rw [F.isSymm_linkingMatrix.apply j i, linkingMatrix_eq_of_curve_eq (G := F)
        (G' := R.join F h) hne (fun e => hne (Fin.natAdd_injective _ _ e))
        (SpatialFramedLink.join_curve_right h j).symm (SpatialFramedLink.join_curve_right h i).symm]

end IsSpinRoot

end Canon.SpinModular

end
