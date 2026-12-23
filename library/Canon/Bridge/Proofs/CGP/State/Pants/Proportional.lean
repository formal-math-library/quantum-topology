import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Monoidal
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.PantsAssociativity
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.PantsUnit
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Snake
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.SnakeZero
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.UnitSphereCut

/-!
# Cobordisms between grading spheres are proportional

The snake followed by an endomorphism of a grading sphere is the creation of a pair followed by
that endomorphism on the new sphere of the same degree, then the snake. Pairs of opposite degrees
are proportional, as pants carry them to the line of the states of the sphere of degree zero and
are undone. So endomorphisms of grading spheres act as scalars, and, undoing pants, every
cobordism from two grading spheres to one acts as a multiple of any pants between them.

## Main results

* `Canon.IsStatePairing.exists_actsAs_identityCylinder`;
* `Canon.IsStatePairing.exists_actsAs_pants`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo]

namespace DecoratedCobordism

/-- The sum with the empty cylinder on the left, entered from its right part, is the cobordism
read into that sum. -/
theorem isDiffeomorphic_relabelIn_ofEmptyLeft {S T : DecoratedSurface r}
    (W : DecoratedCobordism S T) :
    (((empty r).identityCylinder.disjointSum W).relabelIn
        (Relabelling.ofEmptyLeft (empty r) S)).IsDiffeomorphic
      (W.relabel (Relabelling.ofEmptyLeft (empty r) T)) := by
  have : IsEmpty (empty r).identityCylinder.Carrier := Prod.isEmpty_left
  let oS := Relabelling.ofEmptyLeft (empty r) S
  let oT := Relabelling.ofEmptyLeft (empty r) T
  let V := (empty r).identityCylinder.disjointSum W
  let c := Relabelling.sumComm (empty r) T
  let e := Relabelling.sumEmpty T (empty r)
  have h : ((V.relabel (c.trans e)).relabelIn oS).IsDiffeomorphic W := by
    refine ((((isDiffeomorphic_relabel_relabel _ _ _).symm.trans
      (((isDiffeomorphic_relabel_sumComm _ W).relabel _).trans
        ((isDiffeomorphic_relabelIn_relabel _ _ _).trans
          ((isDiffeomorphic_relabel_sumEmpty W (empty r).identityCylinder rfl).relabelIn
            _)))).relabelIn _).trans ?_)
    refine (isDiffeomorphic_relabelIn_relabelIn _ _ _).trans
      ((isDiffeomorphic_relabelIn_relabelIn _ _ _).trans
        ((isDiffeomorphic_relabelIn_congr W (L' := Relabelling.refl S) fun x ↦ ?_).trans
          (isDiffeomorphic_relabelIn_refl W)))
    rfl
  exact ((h.symm.relabel oT).trans ((isDiffeomorphic_relabelIn_relabel _ _ _).trans
    (((isDiffeomorphic_relabel_relabel _ _ _).trans (isDiffeomorphic_relabel_of_eq V _
      (by rintro (x | x); exacts [isEmptyElim x, rfl]))).relabelIn oS))).symm

variable {P : StatePairing r} {S T : DecoratedSurface r}
  {K K' K'' : DecoratedCobordism S T} {c : ℂ}
  (hC : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
    (N : DecoratedCobordism T U), ∃ K, IsComposite M N K)

include hC in
/-- Acting as nothing is acting as nothing times any cobordism. -/
theorem ActsAs.of_zero (h : ActsAs P 0 K K') : ActsAs P 0 K K'' := fun B W _ _ hX _ ↦ by
  obtain ⟨X', hX'⟩ := hC W (B.identityCylinder.disjointSum K')
  rw [h hX hX', zero_smul, zero_smul]

variable
  (hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T) (N : DecoratedCobordism T U)
    K K', IsComposite M N K → IsComposite M N K' → K.IsDiffeomorphic K')
  (hA : ∀ {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S) (N : DecoratedCobordism S T)
    (L : DecoratedCobordism T U) MN NL K K', IsComposite M N MN → IsComposite MN L K →
      IsComposite N L NL → IsComposite M NL K' → K.IsDiffeomorphic K')
  (hL : ∀ {S T : DecoratedSurface r} (M : DecoratedCobordism S T),
    IsComposite S.identityCylinder M M)
  (hP : IsStatePairing P)
  (hZ : ∀ C : DecoratedCobordism (empty r) (empty r), ∃! z, C.IsZValue z)

include hC hU hA hL hP hZ in
/-- States with proportional classes act alike. -/
theorem ActsAs.of_vector_eq_smul {A : DecoratedSurface r}
    {W W' : DecoratedCobordism (empty r) A} {x : ℂ}
    (h : universalSpace.vector (P A) W = x • universalSpace.vector (P A) W') :
    ActsAs P x W W' := fun B W₀ _ _ hX hX' ↦ by
  have : IsEmpty (empty r).identityCylinder.Carrier := Prod.isEmpty_left
  let σ := Relabelling.sumEmpty B (empty r)
  let o := Relabelling.ofEmptyLeft (empty r) (empty r)
  let U := W₀.relabel σ
  let G := (U.disjointSum A.identityCylinder).relabelIn (Relabelling.ofEmptyLeft (empty r) A)
  have e₀ : ((U.disjointSum (empty r).identityCylinder).relabelIn o).IsDiffeomorphic W₀ :=
    (((isDisjointUnion_emptyRight (A := empty r) (B := empty r) U
      (empty r).identityCylinder rfl).isDiffeomorphic_disjointSum.symm.relabelIn o).trans
        ((isDiffeomorphic_relabelIn_changeEmptyIn _ _).trans
          (isDiffeomorphic_changeEmptyIn _))).trans (isDiffeomorphic_relabel_symm W₀ σ).symm
  have key : ∀ (M : DecoratedCobordism (empty r) A) {Y},
      IsComposite W₀ (B.identityCylinder.disjointSum M) Y → IsComposite M G Y := fun M Y hY ↦ by
    have h₁ : IsComposite ((U.disjointSum (empty r).identityCylinder).relabelIn o)
        (B.identityCylinder.disjointSum M) ((U.disjointSum M).relabelIn o) :=
      ((isComposite_identityCylinder U).disjointUnion (hL M) (isDisjointUnion_disjointSum _ _)
        (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)).relabelIn hC hU hA hL o
    have h₂ : IsComposite (((empty r).identityCylinder.disjointSum M).relabelIn o)
        (U.disjointSum A.identityCylinder) ((U.disjointSum M).relabelIn o) :=
      ((hL U).disjointUnion (isComposite_identityCylinder M) (isDisjointUnion_disjointSum _ _)
        (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)).relabelIn hC hU hA hL o
    have e : ((U.disjointSum M).relabelIn o).IsDiffeomorphic Y :=
      hU _ _ _ _ (h₁.of_isDiffeomorphic e₀ (isDiffeomorphic_refl _) (isDiffeomorphic_refl _)) hY
    exact (h₂.of_isDiffeomorphic (isDiffeomorphic_relabelIn_ofEmptyLeft M)
      (isDiffeomorphic_refl _) e).relabelIn_middle hC hU
  exact hP.vector_eq_smul_of_isComposite hC hA hZ h (key W hX) (key W' hX')

include hC hU hA hL in
/-- A creation beside an identity, followed by a cobordism on the last of three surfaces and one
on the first two, is the creation followed by the latter and then the former. -/
theorem isComposite_creation_beside {A D F G : DecoratedSurface r}
    {E E' : DecoratedCobordism (empty r) (D.disjointUnion F)} {N : DecoratedCobordism F F}
    (hE : IsComposite E (D.identityCylinder.disjointSum N) E')
    (R : DecoratedCobordism (A.disjointUnion D) G) {S S'}
    (hS : IsComposite
      ((A.identityCylinder.disjointSum E).relabelIn (Relabelling.sumEmpty A (empty r)).symm)
      ((R.disjointSum F.identityCylinder).relabelIn (Relabelling.sumAssoc A D F).symm) S)
    (hS' : IsComposite S (G.identityCylinder.disjointSum N) S') :
    IsComposite
      ((A.identityCylinder.disjointSum E').relabelIn (Relabelling.sumEmpty A (empty r)).symm)
      ((R.disjointSum F.identityCylinder).relabelIn (Relabelling.sumAssoc A D F).symm) S' := by
  let α := Relabelling.sumAssoc A D F
  have h₁ : IsComposite ((R.disjointSum F.identityCylinder).relabelIn α.symm)
      (G.identityCylinder.disjointSum N) ((R.disjointSum N).relabelIn α.symm) :=
    ((isComposite_identityCylinder R).disjointUnion (hL N) (isDisjointUnion_disjointSum _ _)
      (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)).relabelIn hC hU hA hL _
  have e : (((A.disjointUnion D).identityCylinder.disjointSum N).relabelIn α.symm).IsDiffeomorphic
      ((A.identityCylinder.disjointSum (D.identityCylinder.disjointSum N)).relabel α.symm) :=
    (((((isDiffeomorphic_relabelIn_symm _ α).trans
      ((isDiffeomorphic_relabel_sumAssoc _ _ _).symm.relabelIn α.symm)).relabel α.symm).trans
        ((isDiffeomorphic_relabelIn_relabel _ _ _).trans
          ((isDiffeomorphic_relabel_symm _ α).symm.relabelIn _))).trans
      (((isDisjointUnion_identityCylinder A D).isDiffeomorphic_disjointSum.symm.disjointSum
        (isDiffeomorphic_refl N)).relabelIn _)).symm
  have h₂ : IsComposite (A.identityCylinder.disjointSum (D.identityCylinder.disjointSum N))
      ((R.disjointSum F.identityCylinder).relabelIn α.symm)
      ((R.disjointSum N).relabelIn α.symm) :=
    ((((hL R).disjointUnion (isComposite_identityCylinder N) (isDisjointUnion_disjointSum _ _)
      (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)).relabelIn hC hU hA hL
        α.symm).of_isDiffeomorphic e (isDiffeomorphic_refl _)
          (isDiffeomorphic_refl _)).relabelIn_middle hC hU
  have h₀ := ((isComposite_identityCylinder A.identityCylinder).disjointUnion hE
    (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
    (isDisjointUnion_disjointSum _ _)).relabelIn hC hU hA hL
      (Relabelling.sumEmpty A (empty r)).symm
  obtain ⟨K₁, hK₁⟩ := hC
    ((A.identityCylinder.disjointSum E').relabelIn (Relabelling.sumEmpty A (empty r)).symm)
    ((R.disjointSum F.identityCylinder).relabelIn α.symm)
  obtain ⟨K₂, hK₂⟩ := hC
    ((A.identityCylinder.disjointSum E).relabelIn (Relabelling.sumEmpty A (empty r)).symm)
    ((R.disjointSum N).relabelIn α.symm)
  exact hK₁.of_isDiffeomorphic (isDiffeomorphic_refl _) (isDiffeomorphic_refl _)
    ((hA _ _ _ _ _ _ _ h₀ hK₁ h₂ hK₂).trans (hA _ _ _ _ _ _ _ hS hS' h₁ hK₂).symm)

end DecoratedCobordism

namespace IsStatePairing

variable {P : StatePairing r}

/-- For `r` not divisible by `4` pants are undone up to a non-zero scalar, and every endomorphism
of a grading sphere acts as a multiple of the identity. -/
theorem exists_undo_and_scalar (hr : ¬ 4 ∣ r) (hP : IsStatePairing P) :
    (∀ {k l n : ℤ} {Q : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
        (gradingSphere r n)}, Q.IsPants k l →
      ∃ (Q' : DecoratedCobordism (gradingSphere r n)
          ((gradingSphere r k).disjointUnion (gradingSphere r l))) (c : ℂ) (K : _), c ≠ 0 ∧
        IsComposite Q Q' K ∧ ActsAs P c K
          ((gradingSphere r k).disjointUnion (gradingSphere r l)).identityCylinder) ∧
      ∀ {n : ℤ} (F : DecoratedCobordism (gradingSphere r n) (gradingSphere r n)),
        ∃ c : ℂ, ActsAs P c F (gradingSphere r n).identityCylinder := by
  have hI := ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic (r := r) hr
  have hC : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
      (N : DecoratedCobordism T U), ∃ K, IsComposite M N K := exists_isComposite
  have hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
      (N : DecoratedCobordism T U) K K',
      IsComposite M N K → IsComposite M N K' → K.IsDiffeomorphic K' :=
    fun _ _ _ _ h h' ↦ h.isDiffeomorphic h'
  have hA : ∀ {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S)
      (N : DecoratedCobordism S T) (L : DecoratedCobordism T U) MN NL K K',
      IsComposite M N MN → IsComposite MN L K → IsComposite N L NL → IsComposite M NL K' →
        K.IsDiffeomorphic K' :=
    fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ ↦
      IsComposite.isDiffeomorphic_assoc (fun h h' ↦ h.isDiffeomorphic h') h₁ h₂ h₃ h₄
  have hL : ∀ {S T : DecoratedSurface r} (M : DecoratedCobordism S T),
      IsComposite S.identityCylinder M M := isComposite_identityCylinder_left
  have hZ := existsUnique_isZValue_of_not_dvd hr
  obtain ⟨Bu, hBu⟩ : ∃ B : DecoratedCobordism (empty r) (gradingSphere r 0), B.IsUnitBall := by
    rw [← neg_zero]
    exact exists_isUnitBall r
  have hPA := fun {k l p kl lp n : ℤ} {B : DecoratedSurface r} {Q₁ Q₂ Q₁' Q₂' R R'} ↦
    hP.vector_eq_of_pants_assoc hr (k := k) (l := l) (p := p) (kl := kl) (lp := lp) (n := n)
      (B := B) (Q₁ := Q₁) (Q₂ := Q₂) (Q₁' := Q₁') (Q₂' := Q₂') (R := R) (R' := R')
  have hPuR := fun {k l : ℤ} {B : DecoratedSurface r} {Bu Q R} ↦
    hP.vector_eq_of_pants_unit hr (k := k) (l := l) (B := B) (Bu := Bu) (Q := Q) (R := R)
  obtain ⟨Bd, hcutBd⟩ := hP.exists_test_cut_gradingSphere_zero hr
  have hspan := IsStatePairing.span_vector_eq_top_of_cut hC hU hA hP hZ hI (hcutBd hBu)
  have hcut₀ := IsStatePairing.exists_cut_cap hC hU hA hP hZ hI hr hBu (hcutBd hBu)
  have hsnake : ∀ {l : ℤ} {Q : DecoratedCobordism
      ((gradingSphere r l).disjointUnion (gradingSphere r (-l))) (gradingSphere r 0)},
      Q.IsPants l (-l) → ∃ (E : DecoratedCobordism (empty r)
          ((gradingSphere r (-l)).disjointUnion (gradingSphere r l))) (a : ℂ), a ≠ 0 ∧
        ∀ {R S}, IsComposite Q (DoubledBall.cap r) R →
          IsComposite (((gradingSphere r l).identityCylinder.disjointSum E).relabelIn
              (Relabelling.sumEmpty (gradingSphere r l) (empty r)).symm)
            ((R.disjointSum (gradingSphere r l).identityCylinder).relabelIn
              (Relabelling.sumAssoc (gradingSphere r l) (gradingSphere r (-l))
                (gradingSphere r l)).symm) S →
          ActsAs P a S ((gradingSphere r l).identityCylinder.relabel
            (Relabelling.ofEmptyLeft (empty r) (gradingSphere r l))) :=
    fun {l} {Q} hQ₁ ↦ by
    by_cases hl : l = 0
    · subst hl
      exact IsStatePairing.exists_snake_zero hC hU hA hL hP hZ hPuR hBu hcut₀ hQ₁
    · exact hP.exists_snake hr hl hQ₁
  have hundo := fun {k l n : ℤ} {Q : DecoratedCobordism
      ((gradingSphere r k).disjointUnion (gradingSphere r l)) (gradingSphere r n)}
      (h : Q.IsPants k l) ↦ IsStatePairing.exists_undo_pants hC hU hA hL hP hZ
        (exists_isPants_degrees r) hPA hPuR hBu hcut₀ hsnake h
  refine ⟨hundo, fun {n} F ↦ ?_⟩
  let G := gradingSphere r n
  let D := gradingSphere r (-n)
  let o := Relabelling.ofEmptyLeft (empty r) G
  obtain ⟨Q₁, hQ₁⟩ := exists_isPants_degrees r n (-n) 0 (add_neg_cancel n).symm
  obtain ⟨Q₂, hQ₂⟩ := exists_isPants_degrees r (-n) n 0 (neg_add_cancel n).symm
  obtain ⟨E, a, ha, hS⟩ := hsnake hQ₁
  obtain ⟨Q', c, K, hc, hK, hKc⟩ := hundo hQ₂
  obtain ⟨R, hR⟩ := hC Q₁ (DoubledBall.cap r)
  obtain ⟨T, hT⟩ := hC Bu Q'
  let Cr := fun X : DecoratedCobordism (empty r) (D.disjointUnion G) ↦
    (G.identityCylinder.disjointSum X).relabelIn (Relabelling.sumEmpty G (empty r)).symm
  let V := (R.disjointSum G.identityCylinder).relabelIn (Relabelling.sumAssoc G D G).symm
  -- every pair of opposite degrees is a multiple of the one at the unit
  have hpair : ∀ X : DecoratedCobordism (empty r) (D.disjointUnion G),
      ∃ y : ℂ, ∀ {S S'}, IsComposite (Cr X) V S → IsComposite (Cr T) V S' →
        ActsAs P y S S' := fun X ↦ by
    obtain ⟨X₀, hX₀⟩ := hC X Q₂
    obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.1
      (hspan.ge (Submodule.mem_top (x := universalSpace.vector (P (gradingSphere r 0)) X₀)))
    obtain ⟨X₁, hX₁⟩ := hC X₀ Q'
    have h₁ : ActsAs P y X₁ T := ActsAs.comp_right hC hU hA hP hZ
      (ActsAs.of_vector_eq_smul hC hU hA hL hP hZ hy.symm) hX₁ hT
    have h₂ : ActsAs P c X₁ X :=
      ActsAs.comp_left hC hU hA hP hZ hKc (hX₀.assoc hC hA hX₁ hK) (isComposite_identityCylinder X)
    refine ⟨c⁻¹ * y, fun {S S'} hS hS' ↦ ?_⟩
    exact ActsAs.comp_right hC hU hA hP hZ (ActsAs.relabelIn hC hU hA hL hP hZ
      (ActsAs.beside_left hC hU hA hP hZ ((h₂.symm hc).trans hC h₁) G) _) hS hS'
  obtain ⟨S, hS₀⟩ := hC (Cr E) V
  obtain ⟨S', hS'⟩ := hC S ((empty r).identityCylinder.disjointSum F)
  obtain ⟨E', hE'⟩ := hC E (D.identityCylinder.disjointSum F)
  obtain ⟨ST, hST⟩ := hC (Cr T) V
  obtain ⟨y, hy⟩ := hpair E
  obtain ⟨y', hy'⟩ := hpair E'
  have hid : IsComposite (G.identityCylinder.relabel o)
      ((empty r).identityCylinder.disjointSum F) (F.relabel o) :=
    IsComposite.relabel_left o ((hL _).of_isDiffeomorphic (isDiffeomorphic_refl _)
      (isDiffeomorphic_refl _) (isDiffeomorphic_relabelIn_ofEmptyLeft F))
  have hSF : ActsAs P a S' (F.relabel o) :=
    ActsAs.comp_right hC hU hA hP hZ (hS hR hS₀) hS' hid
  have hS₁ : IsComposite (Cr E') V S' :=
    isComposite_creation_beside hC hU hA hL hE' R hS₀ hS'
  have hbase : ActsAs P (a⁻¹ * y) (G.identityCylinder.relabel o) ST :=
    ((hS hR hS₀).symm ha).trans hC (hy hS₀ hST)
  have hout : ∀ {x}, ActsAs P x (F.relabel o) (G.identityCylinder.relabel o) →
      ActsAs P x F G.identityCylinder := fun h ↦ by
    have hh : ∀ M : DecoratedCobordism G G, IsComposite (M.relabel o)
        (((empty r).disjointUnion G).identityCylinder.relabel o.symm) M := fun M ↦
      (isComposite_relabel_identityCylinder (M.relabel o) o.symm).of_isDiffeomorphic
        (isDiffeomorphic_refl _) (isDiffeomorphic_refl _) (isDiffeomorphic_relabel_symm M o).symm
    exact ActsAs.comp_right hC hU hA hP hZ h (hh F) (hh _)
  rcases eq_or_ne y 0 with rfl | h0
  · rw [mul_zero] at hbase
    exact ⟨0, hout ((ActsAs.comp_right hC hU hA hP hZ (hbase.of_zero hC) hid hid).of_zero hC)⟩
  · exact ⟨_, hout ((((hSF.symm ha).trans hC (hy' hS₁ hST))).trans hC
      (hbase.symm (mul_ne_zero (inv_ne_zero ha) h0)))⟩

/-- For `r` not divisible by `4` every endomorphism of a grading sphere acts as a multiple of the
identity. -/
theorem exists_actsAs_identityCylinder (hr : ¬ 4 ∣ r) (hP : IsStatePairing P) {n : ℤ}
    (F : DecoratedCobordism (gradingSphere r n) (gradingSphere r n)) :
    ∃ c : ℂ, ActsAs P c F (gradingSphere r n).identityCylinder :=
  (exists_undo_and_scalar hr hP).2 F

/-- For `r` not divisible by `4` every cobordism from two grading spheres to that of the summed
degree acts as a multiple of any pants between them. -/
theorem exists_actsAs_pants (hr : ¬ 4 ∣ r) (hP : IsStatePairing P) {k l n : ℤ}
    {Q : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r n)} (hQ : Q.IsPants k l)
    (X : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r n)) :
    ∃ c : ℂ, ActsAs P c X Q := by
  have hC : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
      (N : DecoratedCobordism T U), ∃ K, IsComposite M N K := exists_isComposite
  have hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
      (N : DecoratedCobordism T U) K K',
      IsComposite M N K → IsComposite M N K' → K.IsDiffeomorphic K' :=
    fun _ _ _ _ h h' ↦ h.isDiffeomorphic h'
  have hA : ∀ {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S)
      (N : DecoratedCobordism S T) (L : DecoratedCobordism T U) MN NL K K',
      IsComposite M N MN → IsComposite MN L K → IsComposite N L NL → IsComposite M NL K' →
        K.IsDiffeomorphic K' :=
    fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ ↦
      IsComposite.isDiffeomorphic_assoc (fun h h' ↦ h.isDiffeomorphic h') h₁ h₂ h₃ h₄
  have hL : ∀ {S T : DecoratedSurface r} (M : DecoratedCobordism S T),
      IsComposite S.identityCylinder M M := isComposite_identityCylinder_left
  have hZ := existsUnique_isZValue_of_not_dvd hr
  obtain ⟨hundo, hscalar⟩ := exists_undo_and_scalar hr hP
  obtain ⟨Q', c, K, hc, hK, hKc⟩ := hundo hQ
  obtain ⟨F, hF⟩ := hC Q' X
  obtain ⟨x, hx⟩ := hscalar F
  obtain ⟨Y, hY⟩ := hC K X
  have h₁ : ActsAs P c Y X := ActsAs.comp_right hC hU hA hP hZ hKc hY (hL X)
  have h₂ : ActsAs P x Y Q :=
    ActsAs.comp_left hC hU hA hP hZ hx (hK.assoc hC hA hY hF) (isComposite_identityCylinder Q)
  exact ⟨_, (h₁.symm hc).trans hC h₂⟩

end IsStatePairing

end Canon

end
