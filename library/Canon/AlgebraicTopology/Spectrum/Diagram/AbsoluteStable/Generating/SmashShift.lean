import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable.Generating.SmashFunctor

open CategoryTheory Set Topology PointedTop KTop KTopStar

noncomputable section

local macro "WT" : term =>
  `(InducedCategory (FiniteCW.{0} ⥤ PointedTop.{0})
    (ContinuousFunctorOn.toFunctor (P := IsFiniteCW)))

namespace FiniteCWBased

/-- An object of `W₀` is a compact space (it has a finite CW structure).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6
(p. 13; the category `W₀` of based spaces with a finite CW structure).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem compactSpace_obj (A : FiniteCWBased.{0}) : CompactSpace A.obj :=
  (WSpace.KWSpace.compact_secondCountable_finiteCW (toFiniteCW.obj A)).1

/-- The map `(a, b) ↦ a ∧ b` from `T(A, A') × (A × B)` to `T(A, A') × (A ∧ B)` (identity on the
first factor) is a quotient map, for `A`, `B` in `W₀`: it is proper, as a product of the identity
with a continuous map from a compact space to a Hausdorff one.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7, the sentence before Definition 1.1: a functor between topological categories is
continuous when it is continuous on each space of maps).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem isQuotientMap_prodMap_smash (Y : Type*) [TopologicalSpace Y] (A B : FiniteCWBased.{0}) :
    IsQuotientMap (Prod.map (id : Y → Y)
      (fun p : A.obj × B.obj => (smashPairing A.obj B.obj).toFun p.1 p.2)) := by
  have : CompactSpace A.obj := compactSpace_obj A
  have : CompactSpace B.obj := compactSpace_obj B
  have : T2Space (A.obj.smashProduct B.obj) := (smashW A B).property.1
  have hq : Continuous fun p : A.obj × B.obj => (smashPairing A.obj B.obj).toFun p.1 p.2 :=
    (smashPairing A.obj B.obj).continuous_toFun
  have hp := (isProperMap_id (X := Y)).prodMap hq.isProperMap
  exact hp.isClosedMap.isQuotientMap hp.continuous
    (Function.surjective_id.prodMap fun w => Quot.exists_rep w)

/-- `− ∧ B` is a continuous functor on `W₀`: `T(A, A') → T(A ∧ B, A' ∧ B)`, `g ↦ g ∧ id`, is
continuous for the compact-open topologies, for `A`, `A'`, `B` in `W₀`. So `X(− ∧ B)`, restricted
to `W₀`, is again a W-space on `W₀` (`shiftBased`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered
(p. 7, the sentence before Definition 1.1: a functor between topological categories is
continuous when it is continuous on each space of maps), and §17, unnumbered (p. 49; the
functor `X(− ∧ B)`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem continuous_smashRight_map (B A A' : FiniteCWBased.{0}) :
    Continuous fun n : A.obj ⟶ A'.obj =>
      ((smashRight B).map (ObjectProperty.homMk n : A ⟶ A')).hom := by
  have : CompactSpace A.obj := compactSpace_obj A
  have : T2Space A.obj := A.property.1
  have hF : Continuous fun p : (A.obj ⟶ A'.obj) × (smashW A B).obj =>
      ((smashRight B).map (ObjectProperty.homMk p.1 : A ⟶ A')).hom.1 p.2 := by
    refine (isQuotientMap_prodMap_smash (A.obj ⟶ A'.obj) A B).continuous_iff.mpr ?_
    have he : Continuous fun p : (A.obj ⟶ A'.obj) × A.obj => p.1.1 p.2 :=
      continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    exact (smashPairing A'.obj B.obj).continuous_toFun.comp
      ((he.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd))
  exact (ofFamily (fun n w => ((smashRight B).map (ObjectProperty.homMk n : A ⟶ A')).hom.1 w) hF
    fun n => ((smashRight B).map (ObjectProperty.homMk n : A ⟶ A')).hom.2).continuous

/-- MMSS's `X(− ∧ B)` on `W₀`: for a W-space `X` (the standing `Top` regime, jointly continuous
evaluation) and `B` in `W₀`, the functor `A ↦ X(A ∧ B)` on `W₀` with jointly continuous evaluation
(`continuous_smashRight_map`) and `0 ↦ 0`; a `ContinuousFunctorOn` at `P = W₀`.
`smashBasedToShiftBased X B` lands in it.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered
(p. 49; the functor `X(− ∧ B)`).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def shiftBased (X : WT) (B : FiniteCWBased.{0}) : ContinuousFunctorOn.{0, 0} IsFiniteCWBased where
  toFunctor := smashRight B ⋙ toFiniteCW ⋙ X.toFunctor
  continuous_map K L _ _ _ _ f hf :=
    X.continuous_map (toFiniteCW.obj (smashW K B)) (toFiniteCW.obj (smashW L B))
      (fun t => ((smashRight B).map (ObjectProperty.homMk (f t) : K ⟶ L)).hom)
      (continuous_eval.comp ((continuous_subtype_val.comp (((continuous_smashRight_map B K L).comp
        (ofFamily _ hf fun t => (f t).2).continuous).comp continuous_fst)).prodMk continuous_snd))
  map_const K L := by
    change X.map (toFiniteCW.map ((smashRight B).map
      (ObjectProperty.homMk (const K.obj L.obj)))) = _
    rw [smashRight_map_const]
    exact X.map_const (toFiniteCW.obj (smashW K B)) (toFiniteCW.obj (smashW L B))

/-- The underlying functor of `shiftBased X B` is `X(− ∧ B)`, the target of
`smashBasedToShiftBased X B`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered (printed
p. 49, pdf p. 49).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem shiftBased_toFunctor (X : WT) (B : FiniteCWBased.{0}) :
    (shiftBased X B).toFunctor = smashRight B ⋙ toFiniteCW ⋙ X.toFunctor :=
  rfl

/-- The evaluation `T(A, A') × F(A) → F(A')`, `(n, x) ↦ F(n)(x)`, of a functor `F` from `W₀` to
based k-spaces, on the k-product `k(T(A, A') × F(A))` (as `WSpace.kEval` on `W`).

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (printed
p. 7, pdf p. 7, the sentence before Definition 1.1: a functor between topological categories is
continuous when it is continuous on each space of maps).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def kEvalBased (F : FiniteCWBased.{0} ⥤ KTopStar.Obj.{0}) (A A' : FiniteCWBased.{0}) :
    Pr (kify (A.obj ⟶ A'.obj)) (F.obj A).right → (F.obj A').right :=
  fun z => ap (F.map (ObjectProperty.homMk (fromK (fromP z).1))).right (fromP z).2

/-- A W-space in based k-spaces restricts to `W₀`: its evaluation stays continuous there. Applied
to `X ∧ B` (`WSpace.KWSpace.smash`), this is the source side of `kSmashToShift`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.6 (p. 13),
for W-spaces restricted to `W₀`.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem continuous_kEvalBased_restrict (X : WSpace.KWSpace) (A A' : FiniteCWBased.{0}) :
    Continuous (kEvalBased (toFiniteCW ⋙ X.toFunctor) A A') :=
  X.continuous_eval (toFiniteCW.obj A) (toFiniteCW.obj A')

/-- The target side of `kSmashToShift`: for a W-space `X` in based k-spaces and `B` in `W₀`, the
evaluation of `X(− ∧ B)` on `W₀` is continuous on the k-product: it is `X`'s evaluation after
`(n, x) ↦ (n ∧ id, x)`, continuous by `continuous_smashRight_map` and k-ification.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered (p. 49),
for the W-space `X(− ∧ B)`, and §1 (p. 7), for the evaluation maps of W-spaces.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem continuous_kEvalBased_shift (X : WSpace.KWSpace) (B A A' : FiniteCWBased.{0}) :
    Continuous (kEvalBased (smashRight B ⋙ toFiniteCW ⋙ X.toFunctor) A A') := by
  let m : Pr (kify (A.obj ⟶ A'.obj)) (X.toFunctor.obj (toFiniteCW.obj (smashW A B))).right ⟶
      Pr (kify ((smashW A B).obj ⟶ (smashW A' B).obj))
        (X.toFunctor.obj (toFiniteCW.obj (smashW A B))).right :=
    plift (pfst _ _ ≫ KTop.mk
        (fun t => toK ((smashRight B).map (ObjectProperty.homMk (fromK t) : A ⟶ A')).hom)
        (continuous_toK_comp _ ((continuous_smashRight_map B A A').comp
          WithGeneratedByTopology.continuous_equiv)))
      (psnd _ _)
  exact (X.continuous_eval (toFiniteCW.obj (smashW A B)) (toFiniteCW.obj (smashW A' B))).comp
    m.hom.hom.continuous

/-- The map `a ↦ a ∧ b : A → A ∧ B` of `W`, for a point `b` of `B`, along which `σ` is formed.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered (p. 49),
where the pairing `σ` is defined.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def smashSlice (A B : FiniteCWBased.{0}) (b : B.obj) :
    toFiniteCW.obj A ⟶ toFiniteCW.obj (smashW A B) :=
  ObjectProperty.homMk ((smashPairing A.obj B.obj).slice b)

/-- At the basepoint of `B`, `a ↦ a ∧ b` is the zero map.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered (printed
p. 49, pdf p. 49).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem smashSlice_base (A B : FiniteCWBased.{0}) :
    smashSlice A B B.obj.base = (ObjectProperty.homMk (const A.obj (smashW A B).obj) :
      toFiniteCW.obj A ⟶ toFiniteCW.obj (smashW A B)) :=
  InducedCategory.hom_ext (Subtype.ext (ContinuousMap.ext fun a =>
    (smashPairing A.obj B.obj).base_right a))

/-- The levelwise map `σ : X(A) ∧ k(B) → X(A ∧ B)`, `[x, b] ↦ X(a ↦ a ∧ b)(x)`, for a W-space `X`
in based k-spaces, as a based map of k-spaces (the k-smash `KTopStar.smash`). Continuity: on
`k(X(A) × k(B))` it is `X`'s evaluation after `(x, b) ↦ (a ↦ a ∧ b, x)`, and the k-smash carries
the quotient topology.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered (p. 49),
where the pairing `σ` is defined.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def kSigma (X : WSpace.KWSpace) (B A : FiniteCWBased.{0}) :
    KTopStar.smash (X.toFunctor.obj (toFiniteCW.obj A)) (ofPt (kify B.obj) (toK B.obj.base)) ⟶
      X.toFunctor.obj (toFiniteCW.obj (smashW A B)) :=
  bmk (smashLift (A := X.toFunctor.obj (toFiniteCW.obj A))
      (B := ofPt (kify B.obj) (toK B.obj.base))
      (fun x b => ap (X.toFunctor.map (smashSlice A B (fromK b))).right x)
      (base (X.toFunctor.obj (toFiniteCW.obj (smashW A B))))
      (fun _ => ap_base _)
      (fun x => by
        change ap (X.toFunctor.map (smashSlice A B B.obj.base)).right x = _
        rw [smashSlice_base]
        exact congrArg (fun f => ap f.right x)
          (X.map_const (toFiniteCW.obj A) (toFiniteCW.obj (smashW A B)))))
    (by
      let m : Pr (X.toFunctor.obj (toFiniteCW.obj A)).right (kify B.obj) ⟶
          Pr (kify (A.obj ⟶ (smashW A B).obj)) (X.toFunctor.obj (toFiniteCW.obj A)).right :=
        plift (psnd _ _ ≫ KTop.mk (fun b => toK ((smashPairing A.obj B.obj).slice (fromK b)))
            (continuous_toK_comp _ ((smashPairing A.obj B.obj).slice.continuous.comp
              WithGeneratedByTopology.continuous_equiv)))
          (pfst _ _)
      exact continuous_quot_lift _
        ((X.continuous_eval (toFiniteCW.obj A) (toFiniteCW.obj (smashW A B))).comp
          m.hom.hom.continuous))
    (ap_base _)

/-- MMSS's map `X ∧ B → X(− ∧ B)` of W-spaces in based k-spaces, with `B` fixed in `W₀`, on `W₀`:
at each `A` the pairing `σ : X(A) ∧ B → X(A ∧ B)` (`kSigma`), natural in `A`. Its source `X ∧ B`
(`WSpace.KWSpace.smash`, `B` k-ified) and its target `X(− ∧ B)` have continuous evaluation on `W₀`
(`continuous_kEvalBased_restrict`, `continuous_kEvalBased_shift`).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered (p. 49),
where the map `X ∧ B → X(− ∧ B)` is introduced.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
def kSmashToShift (X : WSpace.KWSpace) (B : FiniteCWBased.{0}) :
    toFiniteCW ⋙ (X.smash (ofPt (kify B.obj) (toK B.obj.base))).toFunctor ⟶
      smashRight B ⋙ toFiniteCW ⋙ X.toFunctor where
  app A := kSigma X B A
  naturality A A' g := Under.UnderMorphism.ext (hom_ext' (smash_ind fun x b => by
    have e : toFiniteCW.map g ≫ smashSlice A' B (fromK b) =
        smashSlice A B (fromK b) ≫ toFiniteCW.map ((smashRight B).map g) :=
      InducedCategory.hom_ext (Subtype.ext (ContinuousMap.ext fun _ => rfl))
    have h1 := congrArg (fun f => ap f.right x)
      (X.toFunctor.map_comp (toFiniteCW.map g) (smashSlice A' B (fromK b)))
    have h2 := congrArg (fun f => ap f.right x)
      (X.toFunctor.map_comp (smashSlice A B (fromK b)) (toFiniteCW.map ((smashRight B).map g)))
    rw [e] at h1
    exact h1.symm.trans h2))

/-- `kSmashToShift` on a point `[x, b]`: `X(a ↦ a ∧ b)(x)`.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered (printed
p. 49, pdf p. 49).
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem kSmashToShift_apply (X : WSpace.KWSpace) (B A : FiniteCWBased.{0})
    (x : (X.toFunctor.obj (toFiniteCW.obj A)).right) (b : B.obj) :
    ap ((kSmashToShift X B).app A).right (smk x (toK b)) =
      ap (X.toFunctor.map (smashSlice A B b)).right x :=
  rfl

/-- On a standing W-space `X`, the k-space map agrees with the `Top` one: at `[x, b]` the map
`kSmashToShift (ofW X) B` gives `smashBasedToShiftBased X B` at `x ∧ b`, k-ified.

See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §17, unnumbered (p. 49),
and §1 (p. 7), for the passage between spaces and k-spaces.
Catalogue: ht-con-generating-set-k-of-absolute-acyclic-q-cofibrations-of-w-spa. -/
theorem kSmashToShift_ofW (X : WT) (B A : FiniteCWBased.{0}) (x : X.obj (toFiniteCW.obj A))
    (b : B.obj) :
    ap ((kSmashToShift (WSpace.KWSpace.ofW X) B).app A).right (smk (toK x) (toK b)) =
      toK (((smashBasedToShiftBased X B).app A).1 (SmashProduct.mk _ _ x b)) :=
  rfl

end FiniteCWBased
