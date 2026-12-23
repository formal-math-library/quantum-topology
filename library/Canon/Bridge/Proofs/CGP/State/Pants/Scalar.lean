import Canon.Bridge.Proofs.CGP.State.Pants.Proportional
import Canon.Bridge.Proofs.CGP.State.Pants.ScalarExtension

/-!
# The scalars of a second family of pants

A family of cobordisms from two grading spheres to the sphere of the summed degree that is
associative, unital and has non-zero snakes in non-zero degrees acts as a family of pants times a
non-vanishing normalised cocycle of degrees. Degrees whose sphere acts as zero beside every surface
leave the scalar free; the other degrees form a subgroup, from which the cocycle extends.

## Main results

* `Canon.IsStatePairing.exists_pantsScalar`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r}

namespace DecoratedCobordism

variable {S T U : DecoratedSurface r} {K K' : DecoratedCobordism S T} {c c' : ℂ}

/-- Two cobordisms that act as zero act alike up to every scalar. -/
theorem ActsAs.of_zero_zero (h : ActsAs P 0 K K) (h' : ActsAs P 0 K' K') : ActsAs P c K K' :=
  fun _ _ _ _ hX hX' ↦ by rw [h hX hX, h' hX' hX', zero_smul, zero_smul, smul_zero]

/-- A multiple of what acts as zero acts as zero. -/
theorem ActsAs.zero_of_zero (h : ActsAs P c K K') (h' : ActsAs P 0 K' K') : ActsAs P 0 K K :=
  fun B W X X₂ hX hX₂ ↦ by
    obtain ⟨X', hX'⟩ := exists_isComposite W (B.identityCylinder.disjointSum K')
    rw [h hX hX', h' hX' hX', zero_smul, zero_smul, smul_zero]

/-- What acts as zero times a cobordism acts as zero. -/
theorem ActsAs.zero_self (h : ActsAs P 0 K K') : ActsAs P 0 K K :=
  ActsAs.of_zero exists_isComposite h

/-- The scalar by which a cobordism acts as one that does not act as zero is unique. -/
theorem ActsAs.scalar_unique (h : ActsAs P c K K') (h' : ActsAs P c' K K')
    (hne : ¬ ActsAs P 0 K' K') : c = c' := by
  by_contra hcc
  refine hne fun B W X X₂ hX _ ↦ ?_
  obtain ⟨Y, hY⟩ := exists_isComposite W (B.identityCylinder.disjointSum K)
  have e : (c - c') • universalSpace.vector (P (B.disjointUnion T)) X = 0 := by
    rw [sub_smul, ← h hY hX, ← h' hY hX, sub_self]
  rw [zero_smul, (smul_eq_zero.1 e).resolve_left (sub_ne_zero.2 hcc)]

end DecoratedCobordism

namespace IsStatePairing

/-- Composites are associative up to diffeomorphism. -/
theorem composite_assoc {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S)
    (N : DecoratedCobordism S T) (L : DecoratedCobordism T U) (MN : DecoratedCobordism R T)
    (NL : DecoratedCobordism S U) (K K' : DecoratedCobordism R U) (h₁ : IsComposite M N MN)
    (h₂ : IsComposite MN L K) (h₃ : IsComposite N L NL) (h₄ : IsComposite M NL K') :
    K.IsDiffeomorphic K' :=
  IsComposite.isDiffeomorphic_assoc (fun h h' ↦ h.isDiffeomorphic h') h₁ h₂ h₃ h₄

/-- Composites are unique up to diffeomorphism. -/
theorem composite_unique {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
    (N : DecoratedCobordism T U) (K K' : DecoratedCobordism S U) (h : IsComposite M N K)
    (h' : IsComposite M N K') : K.IsDiffeomorphic K' :=
  h.isDiffeomorphic h'

variable (hr : ¬ 4 ∣ r) (hP : IsStatePairing P) {S T U : DecoratedSurface r}
  {K K' : DecoratedCobordism S T} {c : ℂ}

include hr hP in
theorem actsAs_comp_left (h : ActsAs P c K K') {J : DecoratedCobordism U S}
    {L L' : DecoratedCobordism U T} (h₁ : IsComposite J K L) (h₂ : IsComposite J K' L') :
    ActsAs P c L L' :=
  h.comp_left exists_isComposite composite_unique composite_assoc hP
    (existsUnique_isZValue_of_not_dvd hr) h₁ h₂

include hr hP in
theorem actsAs_comp_right (h : ActsAs P c K K') {J : DecoratedCobordism T U}
    {L L' : DecoratedCobordism S U} (h₁ : IsComposite K J L) (h₂ : IsComposite K' J L') :
    ActsAs P c L L' :=
  h.comp_right exists_isComposite composite_unique composite_assoc hP
    (existsUnique_isZValue_of_not_dvd hr) h₁ h₂

include hr hP in
theorem actsAs_beside_left (h : ActsAs P c K K') (C : DecoratedSurface r) :
    ActsAs P c (C.identityCylinder.disjointSum K) (C.identityCylinder.disjointSum K') :=
  h.beside_left exists_isComposite composite_unique composite_assoc hP
    (existsUnique_isZValue_of_not_dvd hr) C

include hr hP in
theorem actsAs_beside_right (h : ActsAs P c K K') (C : DecoratedSurface r) :
    ActsAs P c (K.disjointSum C.identityCylinder) (K'.disjointSum C.identityCylinder) :=
  h.beside_right exists_isComposite composite_unique composite_assoc
    isComposite_identityCylinder_left hP (existsUnique_isZValue_of_not_dvd hr) C

include hr hP in
theorem actsAs_relabelIn (h : ActsAs P c K K') (L : Relabelling U S) :
    ActsAs P c (K.relabelIn L) (K'.relabelIn L) :=
  h.relabelIn exists_isComposite composite_unique composite_assoc
    isComposite_identityCylinder_left hP (existsUnique_isZValue_of_not_dvd hr) L

include hr hP in
theorem actsAs_of_isDiffeomorphic (h : K.IsDiffeomorphic K') : ActsAs P 1 K K' :=
  h.actsAs composite_unique hP (existsUnique_isZValue_of_not_dvd hr)

include hr hP in
/-- A cobordism into a surface whose identity acts as zero acts as zero. -/
theorem actsAs_zero_of_target (h : ActsAs P 0 T.identityCylinder T.identityCylinder)
    (K : DecoratedCobordism S T) : ActsAs P 0 K K :=
  actsAs_comp_left hr hP h (isComposite_identityCylinder K) (isComposite_identityCylinder K)

include hr hP in
/-- A cobordism out of a surface whose identity acts as zero acts as zero. -/
theorem actsAs_zero_of_source (h : ActsAs P 0 S.identityCylinder S.identityCylinder)
    (K : DecoratedCobordism S T) : ActsAs P 0 K K :=
  actsAs_comp_right hr hP h (isComposite_identityCylinder_left K)
    (isComposite_identityCylinder_left K)

include hr hP in
/-- Acting as zero passes to relabelled surfaces. -/
theorem actsAs_zero_relabel (h : ActsAs P 0 S.identityCylinder S.identityCylinder)
    (L : Relabelling S T) : ActsAs P 0 T.identityCylinder T.identityCylinder := by
  have e : ((T.identityCylinder.relabelIn L).relabelIn L.symm).IsDiffeomorphic
      T.identityCylinder :=
    (isDiffeomorphic_relabelIn_relabelIn _ _ _).trans
      ((isDiffeomorphic_relabelIn_congr _ (L' := Relabelling.refl T) fun x ↦
        L.toDiffeomorph.apply_symm_apply x).trans (isDiffeomorphic_relabelIn_refl _))
  exact (actsAs_of_isDiffeomorphic hr hP e.symm).zero_of_zero
    (actsAs_relabelIn hr hP (actsAs_zero_of_source hr hP h _) L.symm)

include hr hP in
/-- A surface beside one whose identity acts as zero has an identity that acts as zero. -/
theorem actsAs_zero_union {A : DecoratedSurface r}
    (h : ActsAs P 0 A.identityCylinder A.identityCylinder) (B : DecoratedSurface r) :
    ActsAs P 0 (A.disjointUnion B).identityCylinder (A.disjointUnion B).identityCylinder ∧
      ActsAs P 0 (B.disjointUnion A).identityCylinder (B.disjointUnion A).identityCylinder :=
  ⟨(actsAs_of_isDiffeomorphic hr hP
      (isDisjointUnion_identityCylinder A B).isDiffeomorphic_disjointSum).zero_of_zero
        (actsAs_beside_right hr hP h B),
    (actsAs_of_isDiffeomorphic hr hP
      (isDisjointUnion_identityCylinder B A).isDiffeomorphic_disjointSum).zero_of_zero
        (actsAs_beside_left hr hP h B)⟩

include hr hP in
/-- A cobordism with a non-zero snake acts as zero only if the identity of the sphere does. -/
theorem actsAs_zero_of_snake {l : ℤ}
    {Q : DecoratedCobordism ((gradingSphere r l).disjointUnion (gradingSphere r (-l)))
      (gradingSphere r 0)}
    {C : DecoratedCobordism (gradingSphere r 0) (empty r)}
    {E : DecoratedCobordism (empty r)
      ((gradingSphere r (-l)).disjointUnion (gradingSphere r l))} {a : ℂ} (ha : a ≠ 0)
    (hs : ∀ {R S}, IsComposite Q C R →
      IsComposite (((gradingSphere r l).identityCylinder.disjointSum E).relabelIn
          (Relabelling.sumEmpty (gradingSphere r l) (empty r)).symm)
        ((R.disjointSum (gradingSphere r l).identityCylinder).relabelIn
          (Relabelling.sumAssoc (gradingSphere r l) (gradingSphere r (-l))
            (gradingSphere r l)).symm) S →
        ActsAs P a S ((gradingSphere r l).identityCylinder.relabel
          (Relabelling.ofEmptyLeft (empty r) (gradingSphere r l))))
    (hQ : ActsAs P 0 Q Q) :
    ActsAs P 0 (gradingSphere r l).identityCylinder (gradingSphere r l).identityCylinder := by
  let o := Relabelling.ofEmptyLeft (empty r) (gradingSphere r l)
  obtain ⟨R, hR⟩ := exists_isComposite Q C
  obtain ⟨S, hS⟩ := exists_isComposite
    (((gradingSphere r l).identityCylinder.disjointSum E).relabelIn
      (Relabelling.sumEmpty (gradingSphere r l) (empty r)).symm)
    ((R.disjointSum (gradingSphere r l).identityCylinder).relabelIn
      (Relabelling.sumAssoc (gradingSphere r l) (gradingSphere r (-l))
        (gradingSphere r l)).symm)
  have hS0 : ActsAs P 0 S S := actsAs_comp_left hr hP (actsAs_relabelIn hr hP
    (actsAs_beside_right hr hP (actsAs_comp_right hr hP hQ hR hR) _) _) hS hS
  have h0 : ActsAs P 0 ((gradingSphere r l).identityCylinder.relabel o)
      ((gradingSphere r l).identityCylinder.relabel o) :=
    ((hs hR hS).symm ha).zero_of_zero hS0
  have hh : IsComposite ((gradingSphere r l).identityCylinder.relabel o)
      (((empty r).disjointUnion (gradingSphere r l)).identityCylinder.relabel o.symm)
      (gradingSphere r l).identityCylinder :=
    (isComposite_relabel_identityCylinder ((gradingSphere r l).identityCylinder.relabel o)
      o.symm).of_isDiffeomorphic (isDiffeomorphic_refl _) (isDiffeomorphic_refl _)
        (isDiffeomorphic_relabel_symm _ o).symm
  exact actsAs_comp_right hr hP h0 hh hh

include hr hP in
/-- The snakes of pants of opposite degrees are non-zero multiples of the identity. -/
theorem exists_snake_of_isPants {l : ℤ}
    {Q : DecoratedCobordism ((gradingSphere r l).disjointUnion (gradingSphere r (-l)))
      (gradingSphere r 0)} (hQ : Q.IsPants l (-l)) :
    ∃ (E : DecoratedCobordism (empty r)
        ((gradingSphere r (-l)).disjointUnion (gradingSphere r l))) (a : ℂ), a ≠ 0 ∧
      ∀ {R S}, IsComposite Q (DoubledBall.cap r) R →
        IsComposite (((gradingSphere r l).identityCylinder.disjointSum E).relabelIn
            (Relabelling.sumEmpty (gradingSphere r l) (empty r)).symm)
          ((R.disjointSum (gradingSphere r l).identityCylinder).relabelIn
            (Relabelling.sumAssoc (gradingSphere r l) (gradingSphere r (-l))
              (gradingSphere r l)).symm) S →
        ActsAs P a S ((gradingSphere r l).identityCylinder.relabel
          (Relabelling.ofEmptyLeft (empty r) (gradingSphere r l))) := by
  by_cases hl : l = 0
  · subst hl
    have hI := ColouredTriple.IsExtendedCGPInvariant.of_isDiffeomorphic (r := r) hr
    have hZ := existsUnique_isZValue_of_not_dvd hr
    obtain ⟨Bu, hBu⟩ : ∃ B : DecoratedCobordism (empty r) (gradingSphere r 0),
        B.IsUnitBall := by
      rw [← neg_zero]
      exact exists_isUnitBall r
    obtain ⟨Bd, hcutBd⟩ := hP.exists_test_cut_gradingSphere_zero hr
    exact IsStatePairing.exists_snake_zero exists_isComposite composite_unique composite_assoc
      isComposite_identityCylinder_left hP hZ
      (fun hB hQ hR _ _ hX ↦ hP.vector_eq_of_pants_unit hr hB hQ hR hX) hBu
      (IsStatePairing.exists_cut_cap exists_isComposite composite_unique composite_assoc hP hZ hI
        hr hBu (hcutBd hBu)) hQ
  · exact hP.exists_snake hr hl hQ

include hr hP in
/-- The unit ball has a class other than zero. -/
theorem vector_unitBall_ne_zero {Bu : DecoratedCobordism (empty r) (gradingSphere r 0)}
    (hBu : Bu.IsUnitBall) : universalSpace.vector (P (gradingSphere r 0)) Bu ≠ 0 := fun h ↦ by
  obtain ⟨C, z, hz, hC', hzv⟩ := DoubledBall.exists_isComposite_cap r hr hBu
  refine hz ((existsUnique_isZValue_of_not_dvd hr C).unique hzv ?_)
  have hv := (hP _ (DoubledBall.cap r) Bu).2 C hC'
  rwa [← universalSpace.evaluate_vector (Z := P _) (DoubledBall.cap r) Bu, h, map_zero] at hv

include hr hP in
/-- Pants of opposite degrees act as zero only if the sphere does. -/
theorem actsAs_zero_of_pants_opposite {l : ℤ}
    {Q : DecoratedCobordism ((gradingSphere r l).disjointUnion (gradingSphere r (-l)))
      (gradingSphere r 0)} (hQ : Q.IsPants l (-l)) (h : ActsAs P 0 Q Q) :
    ActsAs P 0 (gradingSphere r l).identityCylinder (gradingSphere r l).identityCylinder := by
  obtain ⟨E, a, ha, hs⟩ := exists_snake_of_isPants hr hP hQ
  exact actsAs_zero_of_snake hr hP ha hs h

include hr hP in
/-- The sphere of degree zero does not act as zero. -/
theorem not_actsAs_zero_gradingSphere_zero :
    ¬ ActsAs P 0 (gradingSphere r 0).identityCylinder (gradingSphere r 0).identityCylinder := by
  intro h
  obtain ⟨Bu, hBu⟩ : ∃ B : DecoratedCobordism (empty r) (gradingSphere r 0),
      B.IsUnitBall := by
    rw [← neg_zero]
    exact exists_isUnitBall r
  refine vector_unitBall_ne_zero hr hP hBu ?_
  have hh : ActsAs P 0 Bu Bu := actsAs_zero_of_target hr hP h Bu
  have : IsEmpty (empty r).identityCylinder.Carrier := Prod.isEmpty_left
  let o := Relabelling.ofEmptyLeft (empty r) (gradingSphere r 0)
  let o' := (Relabelling.ofEmptyLeft (empty r) (empty r))
  have hV : ((((empty r).identityCylinder.disjointSum Bu).relabel o.symm).relabelIn
      o').IsDiffeomorphic Bu :=
    (isDiffeomorphic_relabelIn_relabel _ _ _).symm.trans
      (((isDiffeomorphic_relabelIn_ofEmptyLeft Bu).relabel o.symm).trans
        (isDiffeomorphic_relabel_symm Bu o).symm)
  have e := ActsAs.vector_eq_smul_of_sum exists_isComposite composite_unique composite_assoc hP
    (existsUnique_isZValue_of_not_dvd hr) hh o' o.symm hV hV
    (isComposite_identityCylinder_left Bu) (isComposite_identityCylinder_left Bu)
  rwa [zero_smul] at e

include hr hP in
/-- Pants that do not act as zero are undone on the other side by the same scalar. -/
theorem exists_undo {k l n : ℤ}
    {Q : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r n)} (hQ : Q.IsPants k l) :
    ∃ (Q' : DecoratedCobordism (gradingSphere r n)
        ((gradingSphere r k).disjointUnion (gradingSphere r l))) (c : ℂ) (K : _),
      c ≠ 0 ∧ IsComposite Q Q' K ∧
      ActsAs P c K ((gradingSphere r k).disjointUnion (gradingSphere r l)).identityCylinder ∧
      (¬ ActsAs P 0 Q Q → ∀ F, IsComposite Q' Q F →
        ActsAs P c F (gradingSphere r n).identityCylinder) := by
  obtain ⟨Q', c, K, hc, hK, hKc⟩ := (exists_undo_and_scalar hr hP).1 hQ
  refine ⟨Q', c, K, hc, hK, hKc, fun hne F hF ↦ ?_⟩
  obtain ⟨x, hx⟩ := (exists_undo_and_scalar hr hP).2 F
  obtain ⟨Y, hY⟩ := exists_isComposite K Q
  have h₁ : ActsAs P c Y Q :=
    actsAs_comp_right hr hP hKc hY (isComposite_identityCylinder_left Q)
  have h₂ : ActsAs P x Y Q := actsAs_comp_left hr hP hx
    (hK.assoc exists_isComposite composite_assoc hY hF) (isComposite_identityCylinder Q)
  exact h₁.scalar_unique h₂ hne ▸ hx

include hr hP in
/-- Two spheres side by side act as zero only if one of them does. -/
theorem actsAs_zero_of_union {k l : ℤ}
    (h : ActsAs P 0 ((gradingSphere r k).disjointUnion (gradingSphere r l)).identityCylinder
      ((gradingSphere r k).disjointUnion (gradingSphere r l)).identityCylinder)
    (hl : ¬ ActsAs P 0 (gradingSphere r l).identityCylinder (gradingSphere r l).identityCylinder) :
    ActsAs P 0 (gradingSphere r k).identityCylinder (gradingSphere r k).identityCylinder := by
  let G := gradingSphere r
  obtain ⟨Q, hQ⟩ := exists_isPants_degrees r l (-l) 0 (add_neg_cancel l).symm
  obtain ⟨Q₀, hQ₀⟩ := exists_isPants_degrees r k 0 k (add_zero k).symm
  obtain ⟨Bu, hBu⟩ : ∃ B : DecoratedCobordism (empty r) (gradingSphere r 0),
      B.IsUnitBall := by
    rw [← neg_zero]
    exact exists_isUnitBall r
  obtain ⟨Q', c, K, hc, -, -, hF⟩ := exists_undo hr hP hQ
  obtain ⟨T, hT⟩ := exists_isComposite Bu Q'
  obtain ⟨F, hQF⟩ := exists_isComposite Q' Q
  obtain ⟨Y, hY⟩ := exists_isComposite T Q
  have hYB : ActsAs P c Y Bu := actsAs_comp_left hr hP
    (hF (fun h ↦ hl (actsAs_zero_of_pants_opposite hr hP hQ h)) F hQF)
    (hT.assoc exists_isComposite composite_assoc hY hQF) (isComposite_identityCylinder Bu)
  have h3 := actsAs_zero_relabel hr hP (actsAs_zero_union hr hP h (G (-l))).1
    (Relabelling.sumAssoc (G k) (G l) (G (-l)))
  have hkY : ActsAs P 0 ((G k).identityCylinder.disjointSum Y)
      ((G k).identityCylinder.disjointSum Y) :=
    have hd := (isComposite_identityCylinder (G k).identityCylinder).disjointUnion hY
      (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
      (isDisjointUnion_disjointSum _ _)
    actsAs_comp_right hr hP (actsAs_zero_of_target hr hP h3
      ((G k).identityCylinder.disjointSum T)) hd hd
  have hkB : ActsAs P 0 ((G k).identityCylinder.disjointSum Bu)
      ((G k).identityCylinder.disjointSum Bu) :=
    ((actsAs_beside_left hr hP hYB (G k)).symm hc).zero_of_zero hkY
  obtain ⟨R, hR⟩ := exists_isComposite ((G k).identityCylinder.disjointSum Bu) Q₀
  have hR0 := actsAs_relabelIn hr hP (actsAs_comp_right hr hP hkB hR hR)
    (Relabelling.sumEmpty (G k) (empty r)).symm
  have h1 : ActsAs P 1 (R.relabelIn (Relabelling.sumEmpty (G k) (empty r)).symm)
      (G k).identityCylinder := fun B W X X' hX hX' ↦ by
    rw [one_smul, hP.vector_eq_of_pants_unit hr hBu hQ₀ hR hX]
    exact hP.vector_eq composite_unique (existsUnique_isZValue_of_not_dvd hr)
      (isComposite_identityCylinder W) (hX'.of_isDiffeomorphic (isDiffeomorphic_refl _)
        (isDisjointUnion_identityCylinder B (G k)).isDiffeomorphic_disjointSum.symm
        (isDiffeomorphic_refl _))
  exact (h1.symm one_ne_zero).zero_of_zero hR0

include hr hP in
/-- Pants act as zero only if one of their small spheres does. -/
theorem actsAs_zero_of_pants {k l n : ℤ}
    {Q : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r n)} (hQ : Q.IsPants k l) (h : ActsAs P 0 Q Q)
    (hl : ¬ ActsAs P 0 (gradingSphere r l).identityCylinder (gradingSphere r l).identityCylinder) :
    ActsAs P 0 (gradingSphere r k).identityCylinder (gradingSphere r k).identityCylinder := by
  obtain ⟨Q', c, K, hc, hK, hKc, -⟩ := exists_undo hr hP hQ
  exact actsAs_zero_of_union hr hP
    ((hKc.symm hc).zero_of_zero (actsAs_comp_right hr hP h hK hK)) hl

include hr hP in
/-- Pants followed by pants do not act as zero between spheres that do not. -/
theorem not_actsAs_zero_pants_pants {k l p kl n : ℤ}
    {Q₁ : DecoratedCobordism ((gradingSphere r k).disjointUnion (gradingSphere r l))
      (gradingSphere r kl)}
    {Q₂ : DecoratedCobordism ((gradingSphere r kl).disjointUnion (gradingSphere r p))
      (gradingSphere r n)} (h₁ : Q₁.IsPants k l) (h₂ : Q₂.IsPants kl p)
    (hk : ¬ ActsAs P 0 (gradingSphere r k).identityCylinder (gradingSphere r k).identityCylinder)
    (hl : ¬ ActsAs P 0 (gradingSphere r l).identityCylinder (gradingSphere r l).identityCylinder)
    (hp : ¬ ActsAs P 0 (gradingSphere r p).identityCylinder (gradingSphere r p).identityCylinder)
    {R} (hR : IsComposite (Q₁.disjointSum (gradingSphere r p).identityCylinder) Q₂ R) :
    ¬ ActsAs P 0 R R := fun h ↦ by
  let J := (gradingSphere r p).identityCylinder
  obtain ⟨Q₂', c, K, hc, hK, hKc, -⟩ := exists_undo hr hP h₂
  obtain ⟨Q₁', d, -, hd, -, -, hF⟩ := exists_undo hr hP h₁
  have hne : ¬ ActsAs P 0 Q₁ Q₁ := fun h' ↦ hk (actsAs_zero_of_pants hr hP h₁ h' hl)
  obtain ⟨Y, hY⟩ := exists_isComposite R Q₂'
  have hYJ : ActsAs P c Y (Q₁.disjointSum J) := actsAs_comp_left hr hP hKc
    (hR.assoc exists_isComposite composite_assoc hY hK) (isComposite_identityCylinder _)
  have hJ0 : ActsAs P 0 (Q₁.disjointSum J) (Q₁.disjointSum J) :=
    (hYJ.symm hc).zero_of_zero (actsAs_comp_right hr hP h hY hY)
  obtain ⟨F, hQF⟩ := exists_isComposite Q₁' Q₁
  have hFJ : IsComposite (Q₁'.disjointSum J) (Q₁.disjointSum J) (F.disjointSum J) :=
    hQF.disjointUnion (isComposite_identityCylinder J) (isDisjointUnion_disjointSum _ _)
      (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
  have hU := ((actsAs_beside_right hr hP (hF hne F hQF) (gradingSphere r p)).symm hd).zero_of_zero
    (actsAs_comp_left hr hP hJ0 hFJ hFJ)
  have hkl := actsAs_zero_of_union hr hP ((actsAs_of_isDiffeomorphic hr hP
    (isDisjointUnion_identityCylinder _ _).isDiffeomorphic_disjointSum).zero_of_zero hU) hp
  exact hne (actsAs_zero_of_target hr hP hkl Q₁)

variable {X : ∀ k l n : ℤ, n = k + l → DecoratedCobordism
  ((gradingSphere r k).disjointUnion (gradingSphere r l)) (gradingSphere r n)}

include hr hP in
/-- The degrees whose spheres do not act as zero form a subgroup. -/
theorem exists_liveDegrees : ∃ L : AddSubgroup ℤ, ∀ n, n ∈ L ↔
    ¬ ActsAs P 0 (gradingSphere r n).identityCylinder (gradingSphere r n).identityCylinder := by
  refine ⟨⟨⟨⟨{n | ¬ ActsAs P 0 (gradingSphere r n).identityCylinder
    (gradingSphere r n).identityCylinder}, fun {k l} hk hl h ↦ ?_⟩,
      not_actsAs_zero_gradingSphere_zero hr hP⟩, fun {k} hk h ↦ ?_⟩, fun _ ↦ Iff.rfl⟩
  · obtain ⟨Q, hQ⟩ := exists_isPants_degrees r k l (k + l) rfl
    exact hk (actsAs_zero_of_pants hr hP hQ (actsAs_zero_of_target hr hP h Q) hl)
  · obtain ⟨Q, hQ⟩ := exists_isPants_degrees r k (-k) 0 (add_neg_cancel k).symm
    exact hk (actsAs_zero_of_pants_opposite hr hP hQ (actsAs_zero_of_source hr hP
      (actsAs_zero_union hr hP h (gradingSphere r k)).2 Q))

include hr hP in
/-- **The scalars of a second family of pants.** A family `X` of cobordisms from two grading
spheres to the sphere of the summed degree that is associative, has `Bu'` as right unit, where
`Bu'` has `β` times the class of a unit ball, and has non-zero snakes in non-zero degrees acts as
`c k l` times the pants, for a non-vanishing cocycle `c` with `c k 0 = c 0 l = c 0 0` and
`c 0 0 * β = 1`. -/
theorem exists_pantsScalar
    (hXA : ∀ {k l p kl lp n : ℤ} (h₁ : kl = k + l) (h₂ : n = kl + p) (h₃ : lp = l + p)
      (h₄ : n = k + lp) {R R'},
      IsComposite ((X k l kl h₁).disjointSum (gradingSphere r p).identityCylinder)
        (X kl p n h₂) R →
      IsComposite ((gradingSphere r k).identityCylinder.disjointSum (X l p lp h₃))
        (X k lp n h₄) R' →
      ActsAs P 1 R (R'.relabelIn (Relabelling.sumAssoc _ _ _)))
    {Bu Bu' : DecoratedCobordism (empty r) (gradingSphere r 0)} (hBu : Bu.IsUnitBall) {β : ℂ}
    (hβ : universalSpace.vector (P (gradingSphere r 0)) Bu' =
      β • universalSpace.vector (P (gradingSphere r 0)) Bu)
    (hXR : ∀ {k : ℤ} {R}, IsComposite ((gradingSphere r k).identityCylinder.disjointSum Bu')
      (X k 0 k (add_zero k).symm) R →
        ActsAs P 1 (R.relabelIn (Relabelling.sumEmpty (gradingSphere r k) (empty r)).symm)
          (gradingSphere r k).identityCylinder)
    (hXS : ∀ l : ℤ, l ≠ 0 → ∃ (C : DecoratedCobordism (gradingSphere r 0) (empty r))
      (E : DecoratedCobordism (empty r)
        ((gradingSphere r (-l)).disjointUnion (gradingSphere r l))) (a : ℂ), a ≠ 0 ∧
      ∀ {R S}, IsComposite (X l (-l) 0 (add_neg_cancel l).symm) C R →
        IsComposite (((gradingSphere r l).identityCylinder.disjointSum E).relabelIn
            (Relabelling.sumEmpty (gradingSphere r l) (empty r)).symm)
          ((R.disjointSum (gradingSphere r l).identityCylinder).relabelIn
            (Relabelling.sumAssoc (gradingSphere r l) (gradingSphere r (-l))
              (gradingSphere r l)).symm) S →
        ActsAs P a S ((gradingSphere r l).identityCylinder.relabel
          (Relabelling.ofEmptyLeft (empty r) (gradingSphere r l)))) :
    ∃ c : ℤ → ℤ → ℂ, (∀ k l, c k l ≠ 0) ∧
      (∀ k l m, c k l * c (k + l) m = c l m * c k (l + m)) ∧
      (∀ k, c k 0 = c 0 0) ∧ (∀ l, c 0 l = c 0 0) ∧ c 0 0 * β = 1 ∧
      ∀ {k l n : ℤ} (h : n = k + l) {Q}, Q.IsPants k l → ActsAs P (c k l) (X k l n h) Q := by
  obtain ⟨L, hL⟩ := exists_liveDegrees hr hP
  -- some scalar for every pair of degrees, the same for all targets and pants
  have hex : ∀ k l : ℤ, ∃ c : ℂ, ∀ {n : ℤ} (h : n = k + l) {Q}, Q.IsPants k l →
      ActsAs P c (X k l n h) Q := fun k l ↦ by
    obtain ⟨Q₀, hQ₀⟩ := exists_isPants_degrees r k l (k + l) rfl
    obtain ⟨c, hc⟩ := exists_actsAs_pants hr hP hQ₀ (X k l _ rfl)
    refine ⟨c, fun {n} h {Q} hQ ↦ ?_⟩
    subst h
    have e := hc.trans exists_isComposite
      (actsAs_of_isDiffeomorphic hr hP (hQ₀.isDiffeomorphic hQ))
    rwa [mul_one] at e
  choose c hc using hex
  have hne : ∀ {k l n : ℤ} {Q : DecoratedCobordism
      ((gradingSphere r k).disjointUnion (gradingSphere r l)) (gradingSphere r n)},
      Q.IsPants k l → k ∈ L → l ∈ L → ¬ ActsAs P 0 Q Q :=
    fun hQ hk hl h ↦ (hL _).1 hk (actsAs_zero_of_pants hr hP hQ h ((hL _).1 hl))
  -- the cocycle equation
  have hco : ∀ k ∈ L, ∀ l ∈ L, ∀ p ∈ L, c k l * c (k + l) p = c l p * c k (l + p) := by
    intro k hk l hl p hp
    obtain ⟨Q₁, h₁⟩ := exists_isPants_degrees r k l (k + l) rfl
    obtain ⟨Q₂, h₂⟩ := exists_isPants_degrees r (k + l) p (k + l + p) rfl
    obtain ⟨Q₁', h₁'⟩ := exists_isPants_degrees r l p (l + p) rfl
    obtain ⟨Q₂', h₂'⟩ := exists_isPants_degrees r k (l + p) (k + l + p) (add_assoc k l p)
    let G := gradingSphere r
    obtain ⟨RX, hRX⟩ := exists_isComposite ((X k l _ rfl).disjointSum (G p).identityCylinder)
      (X (k + l) p _ rfl)
    obtain ⟨RX', hRX'⟩ := exists_isComposite
      ((G k).identityCylinder.disjointSum (X l p _ rfl)) (X k (l + p) _ (add_assoc k l p))
    obtain ⟨RQ, hRQ⟩ := exists_isComposite (Q₁.disjointSum (G p).identityCylinder) Q₂
    obtain ⟨RQ', hRQ'⟩ := exists_isComposite ((G k).identityCylinder.disjointSum Q₁') Q₂'
    obtain ⟨M, hM⟩ := exists_isComposite (Q₁.disjointSum (G p).identityCylinder)
      (X (k + l) p _ rfl)
    obtain ⟨M', hM'⟩ := exists_isComposite ((G k).identityCylinder.disjointSum Q₁')
      (X k (l + p) _ (add_assoc k l p))
    have e₁ : ActsAs P (c k l * c (k + l) p) RX RQ :=
      (actsAs_comp_right hr hP (actsAs_beside_right hr hP (hc _ _ rfl h₁) _) hRX hM).trans
        exists_isComposite (actsAs_comp_left hr hP (hc _ _ rfl h₂) hM hRQ)
    have e₂ : ActsAs P (c l p * c k (l + p)) RX' RQ' :=
      (actsAs_comp_right hr hP (actsAs_beside_left hr hP (hc _ _ rfl h₁') _) hRX' hM').trans
        exists_isComposite (actsAs_comp_left hr hP (hc _ _ (add_assoc k l p) h₂') hM' hRQ')
    have eQ : ActsAs P 1 RQ (RQ'.relabelIn (Relabelling.sumAssoc _ _ _)) :=
      fun B W X X' hX hX' ↦ by
        rw [one_smul, hP.vector_eq_of_pants_assoc hr h₁ h₂ h₁' h₂' hRQ hRQ' hX hX']
    have e₃ : ActsAs P (1 * (c l p * c k (l + p) * 1⁻¹)) RX RQ :=
      (hXA rfl rfl rfl (add_assoc k l p) hRX hRX').trans exists_isComposite
        ((actsAs_relabelIn hr hP e₂ _).trans exists_isComposite (eQ.symm one_ne_zero))
    simpa using e₁.scalar_unique e₃
      (not_actsAs_zero_pants_pants hr hP h₁ h₂ ((hL _).1 hk) ((hL _).1 hl) ((hL _).1 hp) hRQ)
  -- the right unit
  have hu : ∀ k ∈ L, c k 0 * β = 1 := by
    intro k hk
    obtain ⟨Q, hQ⟩ := exists_isPants_degrees r k 0 k (add_zero k).symm
    let G := gradingSphere r
    let σ := (Relabelling.sumEmpty (G k) (empty r)).symm
    obtain ⟨RX, hRX⟩ := exists_isComposite ((G k).identityCylinder.disjointSum Bu')
      (X k 0 k (add_zero k).symm)
    obtain ⟨M, hM⟩ := exists_isComposite ((G k).identityCylinder.disjointSum Bu') Q
    obtain ⟨RQ, hRQ⟩ := exists_isComposite ((G k).identityCylinder.disjointSum Bu) Q
    have hB : ActsAs P β Bu' Bu := ActsAs.of_vector_eq_smul exists_isComposite composite_unique
      composite_assoc isComposite_identityCylinder_left hP
      (existsUnique_isZValue_of_not_dvd hr) hβ
    have e₁ : ActsAs P (c k 0 * β) (RX.relabelIn σ) (RQ.relabelIn σ) :=
      actsAs_relabelIn hr hP ((actsAs_comp_left hr hP (hc k 0 (add_zero k).symm hQ) hRX hM).trans
        exists_isComposite (actsAs_comp_right hr hP (actsAs_beside_left hr hP hB _) hM hRQ)) σ
    have eQ : ActsAs P 1 (RQ.relabelIn σ) (G k).identityCylinder := fun B W X X' hX hX' ↦ by
      rw [one_smul, hP.vector_eq_of_pants_unit hr hBu hQ hRQ hX]
      exact hP.vector_eq composite_unique (existsUnique_isZValue_of_not_dvd hr)
        (isComposite_identityCylinder W) (hX'.of_isDiffeomorphic (isDiffeomorphic_refl _)
          (isDisjointUnion_identityCylinder B (G k)).isDiffeomorphic_disjointSum.symm
          (isDiffeomorphic_refl _))
    simpa using ActsAs.scalar_unique (e₁.trans exists_isComposite eQ) (hXR hRX) ((hL _).1 hk)
  have h₀ : c 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one (hu 0 L.zero_mem)
  have hk0 : ∀ k ∈ L, c k 0 = c 0 0 := fun k hk ↦
    mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (hu 0 L.zero_mem))
      ((hu k hk).trans (hu 0 L.zero_mem).symm)
  -- opposite degrees
  have hopp : ∀ l ∈ L, c l (-l) ≠ 0 := fun l hl h ↦ by
    by_cases hl0 : l = 0
    · subst hl0
      exact h₀ (by simpa using h)
    obtain ⟨Q, hQ⟩ := exists_isPants_degrees r l (-l) 0 (add_neg_cancel l).symm
    obtain ⟨C, E, a, ha, hs⟩ := hXS l hl0
    exact (hL _).1 hl (actsAs_zero_of_snake hr hP ha hs
      (h ▸ hc l (-l) (add_neg_cancel l).symm hQ).zero_self)
  have h0l : ∀ l ∈ L, c 0 l = c 0 0 := fun l hl ↦ by
    have h := hco l hl (-l) (L.neg_mem hl) l hl
    rw [add_neg_cancel, neg_add_cancel, hk0 l hl] at h
    have hne0 : c 0 l ≠ 0 := fun h' ↦ by
      rw [h', mul_zero] at h
      rcases mul_eq_zero.1 h.symm with h | h
      exacts [hopp (-l) (L.neg_mem hl) (by rwa [neg_neg]), h₀ h]
    have h2 := hco 0 L.zero_mem 0 L.zero_mem l hl
    rw [zero_add, zero_add] at h2
    exact mul_right_cancel₀ hne0 h2.symm
  have hcne : ∀ k ∈ L, ∀ l ∈ L, c k l ≠ 0 := fun k hk l hl h' ↦ by
    have h := hco k hk l hl (-l) (L.neg_mem hl)
    rw [h', zero_mul, add_neg_cancel, hk0 k hk] at h
    exact mul_ne_zero (hopp l hl) h₀ h.symm
  obtain ⟨c', hne', hco', h₁', h₂', hext⟩ := exists_scalar_extension L h₀ hcne hco hk0 h0l
  refine ⟨c', hne', hco', fun k ↦ (h₁' k).trans (h₁' 0).symm,
    fun l ↦ (h₂' l).trans (h₁' 0).symm, by rw [h₁' 0]; exact hu 0 L.zero_mem,
    fun {k l n} h {Q} hQ ↦ ?_⟩
  by_cases hkl : k ∈ L ∧ l ∈ L
  · rw [hext k hkl.1 l hkl.2]
    exact hc k l h hQ
  · have hdead : ActsAs P 0 ((gradingSphere r k).disjointUnion (gradingSphere r l)).identityCylinder
        ((gradingSphere r k).disjointUnion (gradingSphere r l)).identityCylinder := by
      simp only [hL] at hkl
      by_cases hk : ActsAs P 0 (gradingSphere r k).identityCylinder
          (gradingSphere r k).identityCylinder
      · exact (actsAs_zero_union hr hP hk _).1
      · exact (actsAs_zero_union hr hP (not_not.1 fun hl ↦ hkl ⟨hk, hl⟩) _).2
    exact ActsAs.of_zero_zero (actsAs_zero_of_source hr hP hdead _)
      (actsAs_zero_of_source hr hP hdead _)

end IsStatePairing

end Canon

end
