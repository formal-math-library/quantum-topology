import Canon.Bridge.Proofs.CGP.State.Pants.Scalar

/-!
# Cobordisms up to acting alike

For a pairing by the values, cobordisms up to acting alike compose and add, with relabellings as
invertible classes. The laws of a symmetric monoidal category that the pants comparison uses hold
on the classes, so chains of composites are rewritten there.

## Main definitions

* `Canon.ActsClass`, `Canon.ActsClass.comp`, `Canon.ActsClass.sum`, `Canon.ActsClass.label`,
  `Canon.ActsClass.Acts`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface IsStatePairing

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r}

/-- Acting alike as a setoid on the cobordisms between two surfaces. -/
def actsSetoid (hr : ¬ 4 ∣ r) (hP : IsStatePairing P) (S T : DecoratedSurface r) :
    Setoid (DecoratedCobordism S T) where
  r K K' := ActsAs P 1 K K'
  iseqv :=
    { refl := fun K ↦ actsAs_of_isDiffeomorphic hr hP (isDiffeomorphic_refl K)
      symm := fun h ↦ by simpa using h.symm one_ne_zero
      trans := fun h h' ↦ by simpa using h.trans exists_isComposite h' }

/-- The cobordisms between two surfaces up to acting alike. -/
abbrev ActsClass (hr : ¬ 4 ∣ r) (hP : IsStatePairing P) (S T : DecoratedSurface r) :=
  Quotient (actsSetoid hr hP S T)

namespace ActsClass

variable {hr : ¬ 4 ∣ r} {hP : IsStatePairing P} {Q R S T U V Q' R' S' T' U' : DecoratedSurface r}

/-- The class of a cobordism. -/
def mk (hr : ¬ 4 ∣ r) (hP : IsStatePairing P) (K : DecoratedCobordism S T) :
    ActsClass hr hP S T :=
  Quotient.mk _ K

theorem mk_eq_iff {K K' : DecoratedCobordism S T} :
    mk hr hP K = mk hr hP K' ↔ ActsAs P 1 K K' :=
  Quotient.eq

theorem sound {K K' : DecoratedCobordism S T} (h : K.IsDiffeomorphic K') :
    mk hr hP K = mk hr hP K' :=
  mk_eq_iff.2 (actsAs_of_isDiffeomorphic hr hP h)

/-- The composite of two classes. -/
def comp : ActsClass hr hP R S → ActsClass hr hP S T → ActsClass hr hP R T :=
  Quotient.lift₂ (fun M N ↦ mk hr hP (exists_isComposite M N).choose) fun M N M' N' hM hN ↦ by
    obtain ⟨Y, hY⟩ := exists_isComposite M' N
    refine mk_eq_iff.2 ?_
    have h := (actsAs_comp_right hr hP hM (exists_isComposite M N).choose_spec hY).trans
      exists_isComposite (actsAs_comp_left hr hP hN hY (exists_isComposite M' N').choose_spec)
    simpa using h

/-- Classes compose in the order of writing. -/
instance : HMul (ActsClass hr hP R S) (ActsClass hr hP S T) (ActsClass hr hP R T) :=
  ⟨comp⟩

theorem mk_composite {M : DecoratedCobordism R S} {N : DecoratedCobordism S T} {K}
    (h : IsComposite M N K) : mk hr hP K = mk hr hP M * mk hr hP N :=
  sound (h.isDiffeomorphic (exists_isComposite M N).choose_spec)

theorem comp_assoc (x : ActsClass hr hP R S) (y : ActsClass hr hP S T)
    (z : ActsClass hr hP T U) : x * y * z = x * (y * z) := by
  induction x using Quotient.inductionOn with | _ M => ?_
  induction y using Quotient.inductionOn with | _ N => ?_
  induction z using Quotient.inductionOn with | _ L => ?_
  obtain ⟨MN, h₁⟩ := exists_isComposite M N
  obtain ⟨K, h₂⟩ := exists_isComposite MN L
  obtain ⟨NL, h₃⟩ := exists_isComposite N L
  obtain ⟨K', h₄⟩ := exists_isComposite M NL
  change mk hr hP M * mk hr hP N * mk hr hP L = mk hr hP M * (mk hr hP N * mk hr hP L)
  rw [← mk_composite h₁, ← mk_composite h₂, ← mk_composite h₃, ← mk_composite h₄]
  exact sound (composite_assoc _ _ _ _ _ _ _ h₁ h₂ h₃ h₄)

variable (hr hP) in
/-- The class of an identity cylinder. -/
def one (S : DecoratedSurface r) : ActsClass hr hP S S :=
  mk hr hP S.identityCylinder

theorem one_comp (x : ActsClass hr hP S T) : one hr hP S * x = x := by
  induction x using Quotient.inductionOn with | _ M => ?_
  exact (mk_composite (isComposite_identityCylinder_left M)).symm

theorem comp_one (x : ActsClass hr hP S T) : x * one hr hP T = x := by
  induction x using Quotient.inductionOn with | _ M => ?_
  exact (mk_composite (isComposite_identityCylinder M)).symm

/-- The sum of two classes. -/
def sum : ActsClass hr hP S T → ActsClass hr hP S' T' →
    ActsClass hr hP (S.disjointUnion S') (T.disjointUnion T') :=
  Quotient.lift₂ (fun M N ↦ mk hr hP (M.disjointSum N)) fun M N M' N' hM hN ↦ by
    have key : ∀ (M : DecoratedCobordism S T) (N : DecoratedCobordism S' T'),
        mk hr hP (M.disjointSum N) = mk hr hP (M.disjointSum S'.identityCylinder) *
          mk hr hP (T.identityCylinder.disjointSum N) := fun M N ↦
      mk_composite ((isComposite_identityCylinder M).disjointUnion
        (isComposite_identityCylinder_left N) (isDisjointUnion_disjointSum _ _)
        (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _))
    rw [key, key, mk_eq_iff.2 (actsAs_beside_right hr hP hM _),
      mk_eq_iff.2 (actsAs_beside_left hr hP hN _)]

theorem mk_disjointSum (M : DecoratedCobordism S T) (N : DecoratedCobordism S' T') :
    mk hr hP (M.disjointSum N) = sum (mk hr hP M) (mk hr hP N) :=
  rfl

theorem sum_comp (x : ActsClass hr hP R S) (y : ActsClass hr hP S T)
    (x' : ActsClass hr hP R' S') (y' : ActsClass hr hP S' T') :
    (sum x x') * (sum y y') = sum (x * y) (x' * y') := by
  induction x using Quotient.inductionOn with | _ M => ?_
  induction y using Quotient.inductionOn with | _ N => ?_
  induction x' using Quotient.inductionOn with | _ M' => ?_
  induction y' using Quotient.inductionOn with | _ N' => ?_
  obtain ⟨K, h⟩ := exists_isComposite M N
  obtain ⟨K', h'⟩ := exists_isComposite M' N'
  change mk hr hP (M.disjointSum M') * mk hr hP (N.disjointSum N') =
    sum (mk hr hP M * mk hr hP N) (mk hr hP M' * mk hr hP N')
  rw [← mk_composite h, ← mk_composite h', ← mk_composite (h.disjointUnion h'
    (isDisjointUnion_disjointSum _ _) (isDisjointUnion_disjointSum _ _)
    (isDisjointUnion_disjointSum _ _))]
  rfl

theorem one_sum_one : sum (one hr hP S) (one hr hP T) = one hr hP (S.disjointUnion T) :=
  sound (isDisjointUnion_identityCylinder S T).isDiffeomorphic_disjointSum.symm

variable (hr hP) in
/-- The class of the cylinder of a relabelling. -/
def label (L : Relabelling S T) : ActsClass hr hP S T :=
  mk hr hP (S.identityCylinder.relabel L)

theorem mk_relabel (M : DecoratedCobordism R S) (L : Relabelling S T) :
    mk hr hP (M.relabel L) = mk hr hP M * label hr hP L :=
  mk_composite (isComposite_relabel_identityCylinder M L)

theorem mk_relabelIn (M : DecoratedCobordism S T) (L : Relabelling R S) :
    mk hr hP (M.relabelIn L) = label hr hP L * mk hr hP M :=
  mk_composite (IsComposite.relabel_left L (isComposite_identityCylinder_left (M.relabelIn L)))

theorem label_comp_label (L : Relabelling R S) (L' : Relabelling S T) :
    label hr hP L * label hr hP L' = label hr hP (L.trans L') :=
  (mk_relabel _ L').symm.trans (sound (isDiffeomorphic_relabel_relabel _ _ _))

theorem label_eq_one (L : Relabelling S S) (h : ∀ x, L.toDiffeomorph x = x) :
    label hr hP L = one hr hP S :=
  sound (isDiffeomorphic_relabel_of_eq _ L h)

theorem label_symm_comp (L : Relabelling S T) :
    label hr hP L.symm * label hr hP L = one hr hP T :=
  (label_comp_label _ _).trans (label_eq_one _ fun x ↦ L.toDiffeomorph.apply_symm_apply x)

theorem label_comp_symm (L : Relabelling S T) :
    label hr hP L * label hr hP L.symm = one hr hP S :=
  (label_comp_label _ _).trans (label_eq_one _ fun x ↦ L.toDiffeomorph.symm_apply_apply x)

/-- The bracketing of three is natural. -/
theorem sum_sum_comp_sumAssoc (x : ActsClass hr hP R R') (y : ActsClass hr hP S S')
    (z : ActsClass hr hP T T') :
    sum (sum x y) z * label hr hP (Relabelling.sumAssoc R' S' T') =
      label hr hP (Relabelling.sumAssoc R S T) * (sum x (sum y z)) := by
  induction x using Quotient.inductionOn with | _ L => ?_
  induction y using Quotient.inductionOn with | _ M => ?_
  induction z using Quotient.inductionOn with | _ N => ?_
  change mk hr hP ((L.disjointSum M).disjointSum N) * _ =
    _ * mk hr hP (L.disjointSum (M.disjointSum N))
  rw [← mk_relabel, ← mk_relabelIn]
  exact sound (isDiffeomorphic_relabel_sumAssoc L M N)

/-- Leaving out an empty part on the right is natural. -/
theorem sum_comp_sumEmpty (x : ActsClass hr hP S T) :
    sum x (one hr hP (empty r)) * label hr hP (Relabelling.sumEmpty T (empty r)) =
      label hr hP (Relabelling.sumEmpty S (empty r)) * x := by
  induction x using Quotient.inductionOn with | _ M => ?_
  have : IsEmpty (empty r).identityCylinder.Carrier := Prod.isEmpty_left
  change mk hr hP (M.disjointSum (empty r).identityCylinder) * _ = _ * mk hr hP M
  rw [← mk_relabel, ← mk_relabelIn]
  exact sound (isDiffeomorphic_relabel_sumEmpty M (empty r).identityCylinder rfl)

/-- Adding an empty part on the left is natural. -/
theorem comp_ofEmptyLeft (x : ActsClass hr hP S T) :
    x * label hr hP (Relabelling.ofEmptyLeft (empty r) T) =
      label hr hP (Relabelling.ofEmptyLeft (empty r) S) * (sum (one hr hP (empty r)) x) := by
  induction x using Quotient.inductionOn with | _ M => ?_
  change mk hr hP M * _ = _ * mk hr hP ((empty r).identityCylinder.disjointSum M)
  rw [← mk_relabel, ← mk_relabelIn]
  exact (sound (isDiffeomorphic_relabelIn_ofEmptyLeft M)).symm

/-- The class `x` is `c` times the class `y` beside every surface. -/
def Acts (c : ℂ) : ActsClass hr hP S T → ActsClass hr hP S T → Prop :=
  Quotient.lift₂ (fun K K' ↦ ActsAs P c K K') fun K L K' L' hK hL ↦ propext
    ⟨fun h ↦ by
      simpa using ((hK.symm one_ne_zero).trans exists_isComposite h).trans exists_isComposite hL,
    fun h ↦ by
      simpa using (hK.trans exists_isComposite h).trans exists_isComposite (hL.symm one_ne_zero)⟩

theorem acts_mk {c : ℂ} {K K' : DecoratedCobordism S T} :
    Acts c (mk hr hP K) (mk hr hP K') ↔ ActsAs P c K K' :=
  Iff.rfl

theorem Acts.comp_left {c : ℂ} {y y' : ActsClass hr hP S T} (h : Acts c y y')
    (x : ActsClass hr hP R S) : Acts c (x * y) (x * y') := by
  induction x using Quotient.inductionOn with | _ M => ?_
  induction y using Quotient.inductionOn with | _ K => ?_
  induction y' using Quotient.inductionOn with | _ K' => ?_
  exact actsAs_comp_left hr hP h (exists_isComposite M K).choose_spec
    (exists_isComposite M K').choose_spec

theorem Acts.comp_right {c : ℂ} {x x' : ActsClass hr hP R S} (h : Acts c x x')
    (y : ActsClass hr hP S T) : Acts c (x * y) (x' * y) := by
  induction y using Quotient.inductionOn with | _ N => ?_
  induction x using Quotient.inductionOn with | _ K => ?_
  induction x' using Quotient.inductionOn with | _ K' => ?_
  exact actsAs_comp_right hr hP h (exists_isComposite K N).choose_spec
    (exists_isComposite K' N).choose_spec

theorem Acts.trans {c c' : ℂ} {x y z : ActsClass hr hP S T} (h : Acts c x y) (h' : Acts c' y z) :
    Acts (c * c') x z := by
  induction x using Quotient.inductionOn with | _ K => ?_
  induction y using Quotient.inductionOn with | _ K' => ?_
  induction z using Quotient.inductionOn with | _ K'' => ?_
  exact DecoratedCobordism.ActsAs.trans exists_isComposite h h'

theorem Acts.symm {c : ℂ} (hc : c ≠ 0) {x y : ActsClass hr hP S T} (h : Acts c x y) :
    Acts c⁻¹ y x := by
  induction x using Quotient.inductionOn with | _ K => ?_
  induction y using Quotient.inductionOn with | _ K' => ?_
  exact DecoratedCobordism.ActsAs.symm hc h

end ActsClass

end Canon

end
