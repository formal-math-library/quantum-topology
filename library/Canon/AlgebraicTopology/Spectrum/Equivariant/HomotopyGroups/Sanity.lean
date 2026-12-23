import Canon.AlgebraicTopology.Spectrum.Equivariant.HomotopyGroups
import Canon.AlgebraicTopology.Spectrum.Equivariant.HomotopyGroups.Basic.Sanity
import Canon.Lemmas.Brouwer.OnePoint
import Canon.Lemmas.Spectrum.LineSum
import Canon.Lemmas.Spectrum.LoopMapBijective
import Canon.Lemmas.Topology.OnePointProdLift
import Canon.Lemmas.Topology.OnePointReflection
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.Span
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.RankNullity

universe w u v v'

noncomputable section

open CategoryTheory OnePoint Topology unitInterval

namespace CoordinateFree.GPrespectrum

variable {G : Type w} [Group G] [TopologicalSpace G] {U : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : GUniverse G U} {A : Type v'} [TopologicalSpace A]
  {X : GPrespectrum.{w, u, v} 𝒰} {Z : GPrespectrum.{w, u, v'} 𝒰} {H : Subgroup G}
  {T : 𝒰.indexingSet} {B : Set A} {a : G → A → A}

section Naturality

variable {n : ℕ} {T' : 𝒰.indexingSet} {A' : Type*} [TopologicalSpace A'] {B' : Set A'}
  {a' : G → A' → A'}
variable {A'' A''' : Type*} [TopologicalSpace A''] [TopologicalSpace A'''] {B'' : Set A''}
  {a'' : G → A'' → A''} {B''' : Set A'''} {a''' : G → A''' → A'''}

/-- `id × φ : (S¹)^m × A'' → (S¹)^m × A`.
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
def cubeMap (φ : C(A'', A)) (m : ℕ) : C((Fin m → OnePoint ℝ) × A'', (Fin m → OnePoint ℝ) × A) :=
  (ContinuousMap.id _).prodMap φ

omit [Group G] [TopologicalSpace G] in
/-- `cubeMap_mem`.
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
theorem cubeMap_mem {φ : C(A'', A)} (hB : ∀ y ∈ B'', φ y ∈ B) (m : ℕ) :
    ∀ y ∈ cubeSet B'' m, cubeMap φ m y ∈ cubeSet B m :=
  fun _ h => h.imp id (hB _)

omit [TopologicalSpace G] in
/-- `cubeMap_act`.
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
theorem cubeMap_act {φ : C(A'', A)} (ha : ∀ g ∈ H, ∀ y, φ (a'' g y) = a g (φ y)) (m : ℕ) :
    ∀ g ∈ H, ∀ y, cubeMap φ m (cubeAct a'' m g y) = cubeAct a m g (cubeMap φ m y) :=
  fun g hg y => Prod.ext rfl (ha g hg y.2)

/-- `comap_addAtA`.
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
theorem comap_addAtA
    (φ : C(A'', A)) (hB : ∀ y ∈ B'', φ y ∈ B) (ha : ∀ g ∈ H, ∀ y, φ (a'' g y) = a g (φ y))
    {W : 𝒰.indexingSet} (f g : X.CRep H T B a (n + 1) W) :
    (addAtA f g).comap (cubeMap φ _) (cubeMap_mem hB _) (cubeMap_act ha _) =
      addAtA (f.comap (cubeMap φ _) (cubeMap_mem hB _) (cubeMap_act ha _))
        (g.comap (cubeMap φ _) (cubeMap_mem hB _) (cubeMap_act ha _)) :=
  StableRep.ext (ContinuousMap.ext fun ⟨p, c, y⟩ => by
    obtain ⟨t, ht⟩ := circleQuot_surjective (c (Fin.last n))
    show (addAtA f g).toFun (p, (c, φ y)) = (addAtA _ _).toFun (p, (c, y))
    rw [pinchAt_apply _ _ _ _ _ t ht, pinchAt_apply _ _ _ _ _ t ht, Path.trans_apply,
      Path.trans_apply]
    split_ifs <;> rfl)

/-- `comap_add_cube`.
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
theorem comap_add_cube
    (φ : C(A'', A)) (hB : ∀ y ∈ B'', φ y ∈ B) (ha : ∀ g ∈ H, ∀ y, φ (a'' g y) = a g (φ y))
    (x y : X.cubeClasses H T B a (n + 1)) :
    StableClasses.comap (cubeMap φ _) (cubeMap_mem hB _) (cubeMap_act ha _) (x + y) =
      StableClasses.comap (cubeMap φ _) (cubeMap_mem hB _) (cubeMap_act ha _) x +
        StableClasses.comap (cubeMap φ _) (cubeMap_mem hB _) (cubeMap_act ha _) y := by
  induction x using Quot.ind with | mk f => ?_
  induction y using Quot.ind with | mk g => ?_
  obtain ⟨V, f⟩ := f; obtain ⟨V', g⟩ := g
  show StableClasses.comap _ _ _ (f.cls + g.cls) = (f.comap _ _ _).cls + (g.comap _ _ _).cls
  rw [cls_add_clsA, cls_add_clsA]
  have hl : V.1 ≤ (indexSup V V').1 := le_sup_left
  have hr : V'.1 ≤ (indexSup V V').1 := le_sup_right
  have e := comap_addAtA φ hB ha (f.stab hl) (g.stab hr)
  rw [StableRep.comap_stab, StableRep.comap_stab] at e
  exact congrArg StableRep.cls e

/-- `StableClasses.lineJoin_comap`.
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
theorem StableClasses.lineJoin_comap (L : LineData T T')
    (κ : ConsData B a B' a') (κ'' : ConsData B'' a'' B''' a''') (φ : C(A'', A))
    (hB : ∀ y ∈ B'', φ y ∈ B) (ha : ∀ g ∈ H, ∀ y, φ (a'' g y) = a g (φ y)) (φ' : C(A''', A'))
    (hB' : ∀ y ∈ B''', φ' y ∈ B') (ha' : ∀ g ∈ H, ∀ y, φ' (a''' g y) = a' g (φ' y))
    (hφ : ∀ s y, φ' (κ''.κ (s, y)) = κ.κ (s, φ y)) (c : X.StableClasses H T' B' a') :
    StableClasses.lineJoin L κ'' (StableClasses.comap φ' hB' ha' c) =
      StableClasses.comap φ hB ha (StableClasses.lineJoin L κ c) := by
  induction c using Quot.ind with | mk g => ?_
  exact congrArg StableRep.cls (StableRep.ext (ContinuousMap.ext fun ⟨p, y⟩ => by
    induction p using OnePoint.rec with
    | infty => rfl
    | coe p => exact congrArg (fun z => g.2.toFun (_, z)) (hφ _ _)))

/-- Naturality in `A`, `φ^* : π^H(A/B; sh_T X) → π^H(A''/B''; sh_T X)` is additive for
the group laws `StableClasses.addCommGroup` (any `A`, `A''`).
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
theorem StableClasses.comap_add
    (φ : C(A'', A)) (hB : ∀ y ∈ B'', φ y ∈ B) (ha : ∀ g ∈ H, ∀ y, φ (a'' g y) = a g (φ y))
    (x y : X.StableClasses H T B a) :
    letI := StableClasses.addCommGroup X H T B a
    letI := StableClasses.addCommGroup X H T B'' a''
    StableClasses.comap φ hB ha (x + y) =
      StableClasses.comap φ hB ha x + StableClasses.comap φ hB ha y := by
  let C := chainEquiv X H T B a
  let C'' := chainEquiv X H T B'' a''
  let Φ := StableClasses.comap (X := X) (H := H) (T := (someLine (someLine T).1).1)
    (cubeMap φ 2) (cubeMap_mem hB 2) (cubeMap_act ha 2)
  have key : ∀ u, C'' (Φ u) = StableClasses.comap φ hB ha (C u) := fun u => by
    show StableClasses.lineJoin _ _ (StableClasses.lineJoin _ _ (Φ u)) = _
    rw [StableClasses.lineJoin_comap _ (consSucc B a 1) _ (cubeMap φ 1) (cubeMap_mem hB 1)
      (cubeMap_act ha 1) _ _ _ (fun _ _ => rfl),
      StableClasses.lineJoin_comap _ (consOne B a) _ φ hB ha _ _ _ (fun _ _ => rfl)]
    rfl
  have key' : ∀ u, C''.symm (StableClasses.comap φ hB ha (C u)) = Φ u := fun u => by
    rw [← key, Equiv.symm_apply_apply]
  obtain ⟨u, rfl⟩ := C.surjective x
  obtain ⟨v, rfl⟩ := C.surjective y
  show StableClasses.comap φ hB ha (C (C.symm (C u) + C.symm (C v))) =
    C'' (C''.symm (StableClasses.comap φ hB ha (C u)) +
      C''.symm (StableClasses.comap φ hB ha (C v)))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, key', key', ← key]
  exact congrArg C'' (comap_add_cube (n := 1) φ hB ha u v)

end Naturality

/-- The isomorphism `π^G(S⁰; X) ≅ π^G_0(X)` as abelian groups: `[f] ↦ [f(-, 0)]` is additive for the
group laws of `π^G(S⁰; X)` and of the frame `(0, 0)`.
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
theorem indexedClasses_sZero_addEquiv :
    Nonempty (X.indexedClasses (∞ : OnePoint (Fin 0 → ℝ)) (fun _ s => s) ≃+
      X.homotopyGroup ⊤ botIndex 0) := by
  let φ : C(Fin 0 → OnePoint ℝ, OnePoint (Fin 0 → ℝ)) :=
    .const _ ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))
  have hB : ∀ y ∈ {y : Fin 0 → OnePoint ℝ | ∃ i, y i = ∞},
      φ y ∈ ({∞} : Set (OnePoint (Fin 0 → ℝ))) := fun _ ⟨i, _⟩ => i.elim0
  have e : ∀ c, sZeroEquiv (X := X) c =
      StableClasses.comap φ hB (fun _ _ _ => rfl) c := fun c => by
    induction c using Quot.ind with | mk f => rfl
  exact ⟨AddEquiv.mk' sZeroEquiv fun x y => by
    rw [e, e, e]; exact StableClasses.comap_add φ hB (fun _ _ _ => rfl) x y⟩

/-- `[f] ∧ S¹` is represented by `(p, (y, s)) ↦ P(f(p, y), s)`, the circle last.
See more: Schwede, Global homotopy theory, equation (3.1.29), unnumbered definition preceding
Proposition 3.1.30.
Catalogue: ht-def-suspension-isomorphism. -/
theorem Pairing.classMap_cls (P : X.Pairing Z (∞ : OnePoint ℝ) fun _ s => s)
    {n : ℕ} {W : 𝒰.indexingSet}
    (f : X.StableRep H T {y : Fin n → OnePoint ℝ | ∃ i, y i = ∞} (fun _ y => y) W)
    (g : Z.StableRep H T {y : Fin (n + 1) → OnePoint ℝ | ∃ i, y i = ∞} (fun _ y => y) W)
    (hg : ∀ p y s, g.toFun (p, Fin.snoc y s) = P.map W (f.toFun (p, y), s)) :
    P.classMap H T n (Fin.last n) f.cls = g.cls := by
  have e : P.suspRep (Fin.last n) f = g := by
    ext ⟨p, z⟩
    have := hg p (Fin.init z) (z (Fin.last n))
    rw [Fin.snoc_init_self] at this
    rw [this]
    show P.map W (f.toFun (p, Fin.removeNth (Fin.last n) z), z (Fin.last n)) = _
    rw [Fin.removeNth_last]
  rw [← e]; rfl

/-- `[f] ∧ S¹` is represented by `(p, (y, s)) ↦ f(p, y) ∧ s` on the suspension `X ∧ S¹`. -/
theorem suspensionMap_cls [LocallyCompactSpace G] {n : ℕ} {W : 𝒰.indexingSet}
    (f : X.StableRep H T {y : Fin n → OnePoint ℝ | ∃ i, y i = ∞} (fun _ y => y) W)
    (g : X.suspension.StableRep H T {y : Fin (n + 1) → OnePoint ℝ | ∃ i, y i = ∞} (fun _ y => y) W)
    (hg : ∀ p y s, g.toFun (p, Fin.snoc y s) = suspMk X W (f.toFun (p, y), s)) :
    suspensionMap X H T n f.cls = g.cls :=
  (suspPair X).classMap_cls f g hg

/-- The suspension of the zero class is the zero class.
See more: Schwede, Global homotopy theory, equation (3.1.29), unnumbered definition preceding
Proposition 3.1.30.
Catalogue: ht-def-suspension-isomorphism. -/
theorem suspensionMap_const [LocallyCompactSpace G] {n : ℕ} (W : 𝒰.indexingSet) (h : T.1 ≤ W.1) :
    suspensionMap X H T n
        (StableRep.const X H T {y : Fin n → OnePoint ℝ | ∃ i, y i = ∞} (fun _ y => y) W h).cls =
      (StableRep.const X.suspension H T _ (fun _ y => y) W h).cls :=
  suspensionMap_cls _ _ fun _ _ _ => ((suspPair X).map_base W _).symm

/-- `α[f]` is represented by the adjoint `(p, (y, s)) ↦ f(p, y)(s)`: the based loop `f(p, y)`
evaluated at the last coordinate `s`.
See more: Schwede, Global homotopy theory, equation (3.1.28), unnumbered definition preceding
Proposition 3.1.30.
Catalogue: ht-def-loop-isomorphism. -/
theorem loopMap_cls {n : ℕ} {W : 𝒰.indexingSet}
    (f : X.loop.StableRep H T {y : Fin n → OnePoint ℝ | ∃ i, y i = ∞} (fun _ y => y) W)
    (g : X.StableRep H T {y : Fin (n + 1) → OnePoint ℝ | ∃ i, y i = ∞} (fun _ y => y) W)
    (hg : ∀ p y s, g.toFun (p, Fin.snoc y s) =
      (show ContinuousMap.BasedMap (∞ : OnePoint ℝ) (X.base W) from f.toFun (p, y)).1 s) :
    loopMap X H T n f.cls = g.cls := by
  have e : (loopEval X).suspRep (Fin.last n) f = g := by
    ext ⟨p, z⟩
    have := hg p (Fin.init z) (z (Fin.last n))
    rw [Fin.snoc_init_self] at this
    rw [this]
    show (loopEval X).map W (f.toFun (p, Fin.removeNth (Fin.last n) z), z (Fin.last n)) = _
    rw [Fin.removeNth_last]
    rfl
  rw [← e]; rfl

/-- `α` sends the zero class of `ΩX` to the zero class of `X`.
See more: Schwede, Global homotopy theory, equation (3.1.28), unnumbered definition preceding
Proposition 3.1.30.
Catalogue: ht-def-loop-isomorphism. -/
theorem loopMap_const {n : ℕ} (W : 𝒰.indexingSet) (h : T.1 ≤ W.1) :
    loopMap X H T n
        (StableRep.const X.loop H T {y : Fin n → OnePoint ℝ | ∃ i, y i = ∞} (fun _ y => y) W h).cls =
      (StableRep.const X H T _ (fun _ y => y) W h).cls :=
  loopMap_cls _ _ fun _ _ _ => rfl

/-- The loop isomorphism is bijective, and so is the map of classes of any pairing that exhibits
`Y` as a loop prespectrum of `X`; two points of a level of such a `Y` with the same loops are
equal.
See more: Schwede, Global homotopy theory, equation (3.1.28), unnumbered definition preceding
Proposition 3.1.30.
Catalogue: ht-def-loop-isomorphism. -/
theorem loopMap_bijective_and_classMap_bijective {Y : GPrespectrum.{w, u, v'} 𝒰}
    (P : Y.Pairing X (∞ : OnePoint ℝ) fun _ s => s) (hP : P.IsLoop) (n : ℕ) :
    Function.Bijective (loopMap X H T n) ∧ Function.Bijective (P.classMap H T n (Fin.last n)) ∧
      ∀ (W : 𝒰.indexingSet) (y y' : Y.space W),
        (∀ s, P.map W (y, s) = P.map W (y', s)) → y = y' :=
  ⟨loopMap_bijective X H T n, hP.classMap_bijective H T n, fun _ _ _ h => hP.ext h⟩

/-- The circle reflection `s ↦ -s` of `S¹ = OnePoint ℝ`, fixing `∞`.
See more: Schwede, Global homotopy theory, equation (3.1.28), unnumbered definition preceding
Proposition 3.1.30.
Catalogue: ht-def-loop-isomorphism. -/
def circleNeg : C(OnePoint ℝ, OnePoint ℝ) :=
  ⟨OnePoint.map Neg.neg, (Homeomorph.neg ℝ).onePointCongr.continuous⟩

variable (X) in
/-- The reflected evaluation `ΩX ∧ S¹ → X`, `(f, s) ↦ f(-s)`: a pairing that the
abstract `Pairing.IsLoop` admits and whose loop map is `-α` (the reflection of the loop
coordinate inverts classes; not proved here).
See more: Schwede, Global homotopy theory, equation (3.1.28), unnumbered definition preceding
Proposition 3.1.30.
Catalogue: ht-def-loop-isomorphism. -/
def loopEvalNeg : X.loop.Pairing X (∞ : OnePoint ℝ) fun _ s => s where
  map W := ((loopEval X).map W).comp (.prodMap (.id _) circleNeg)
  map_base _ _ := rfl
  map_infty _ f := f.2
  map_act _ _ _ _ := rfl
  map_structureMap _ _ _ _ _ _ := rfl

variable (X) in
/-- The abstract `Pairing.IsLoop` admits the reflected evaluation too: the reflected evaluation
passes it too (`y ↦ y ∘ (s ↦ -s)` is a homeomorphism of `map_*(S¹, X_W)`), which is why the
source's `α` is `loopMap`, on the concrete evaluation.
See more: Schwede, Global homotopy theory, equation (3.1.28), unnumbered definition preceding
Proposition 3.1.30.
Catalogue: ht-def-loop-isomorphism. -/
theorem loopEvalNeg_isLoop : (loopEvalNeg X).IsLoop := fun W => by
  have hinv : ∀ s, circleNeg (circleNeg s) = s := fun s => by
    induction s using OnePoint.rec with
    | infty => rfl
    | coe t => exact congrArg OnePoint.some (neg_neg t)
  let e : ContinuousMap.BasedMap (∞ : OnePoint ℝ) (X.base W) ≃ₜ
      ContinuousMap.BasedMap (∞ : OnePoint ℝ) (X.base W) :=
    { toFun := fun y => ⟨y.1.comp circleNeg, y.2⟩
      invFun := fun y => ⟨y.1.comp circleNeg, y.2⟩
      left_inv := fun y => Subtype.ext (ContinuousMap.ext fun s => congrArg y.1 (hinv s))
      right_inv := fun y => Subtype.ext (ContinuousMap.ext fun s => congrArg y.1 (hinv s))
      continuous_toFun := ((ContinuousMap.continuous_precomp circleNeg).comp
        continuous_subtype_val).subtype_mk _
      continuous_invFun := ((ContinuousMap.continuous_precomp circleNeg).comp
        continuous_subtype_val).subtype_mk _ }
  exact e.isHomeomorph

/-- If `f = P ∘ (u, s)` and `f' = P ∘ (u, -s)` then `ε_V [f] = [f']`.
See more: Schwede, Global homotopy theory, p. 240, prose.
Catalogue: ht-con-involution-v-on-g-k-x-s-v-induced-by-the-negative-map-of-s-v. -/
theorem epsilon_of_eq {V : 𝒰.indexingSet} (P : X.Pairing Z (∞ : OnePoint ↥V.1) (sphereAct V))
    (hP : P.IsSmash) {n : ℕ} {W : 𝒰.indexingSet}
    (f f' : Z.StableRep H T {y : Fin n → OnePoint ℝ | ∃ i, y i = ∞} (fun _ y => y) W)
    (u : OnePoint ↥(W.1 ⊓ T.1ᗮ) → (Fin n → OnePoint ℝ) → X.space W)
    (s : OnePoint ↥(W.1 ⊓ T.1ᗮ) → (Fin n → OnePoint ℝ) → OnePoint ↥V.1)
    (hf : ∀ p y, f.toFun (p, y) = P.map W (u p y, s p y))
    (hf' : ∀ p y, f'.toFun (p, y) = P.map W (u p y, OnePoint.map Neg.neg (s p y))) :
    epsilon P hP H T n f.cls = f'.cls := by
  have e : f.map (P.negMap hP) = f' := by
    ext ⟨p, y⟩
    show P.negLevel hP W (f.toFun (p, y)) = f'.toFun (p, y)
    rw [hf, hf', P.negLevel_map]; rfl
  rw [← e]; rfl

/-- `ε_V` sends the zero class to the zero class.
See more: Schwede, Global homotopy theory, p. 240, prose.
Catalogue: ht-con-involution-v-on-g-k-x-s-v-induced-by-the-negative-map-of-s-v. -/
theorem epsilon_const {V : 𝒰.indexingSet} (P : X.Pairing Z (∞ : OnePoint ↥V.1) (sphereAct V))
    (hP : P.IsSmash) {n : ℕ} (W : 𝒰.indexingSet) (h : T.1 ≤ W.1) :
    epsilon P hP H T n
      (StableRep.const Z H T {y : Fin n → OnePoint ℝ | ∃ i, y i = ∞} (fun _ y => y) W h).cls =
      (StableRep.const Z H T _ (fun _ y => y) W h).cls :=
  epsilon_of_eq P hP _ _ (fun _ _ => X.base W) (fun _ _ => ∞)
    (fun _ _ => (P.map_base W _).symm) (fun _ _ => (P.map_base W _).symm)

/-- `ε_V` is an involution: `ε_V ∘ ε_V = Id`.
See more: Schwede, Global homotopy theory, p. 240, prose.
Catalogue: ht-con-involution-v-on-g-k-x-s-v-induced-by-the-negative-map-of-s-v. -/
theorem epsilon_epsilon {V : 𝒰.indexingSet} (P : X.Pairing Z (∞ : OnePoint ↥V.1) (sphereAct V))
    (hP : P.IsSmash) {n : ℕ} (c : Z.homotopyGroup H T n) :
    epsilon P hP H T n (epsilon P hP H T n c) = c := by
  induction c using Quot.ind with | mk f => ?_
  obtain ⟨W, f⟩ := f
  have e : (f.map (P.negMap hP)).map (P.negMap hP) = f := by
    refine StableRep.ext ?_
    ext x
    show P.negLevel hP W (P.negLevel hP W (f.toFun x)) = f.toFun x
    obtain ⟨⟨z, s⟩, hz⟩ := (hP W).1.surjective (f.toFun x)
    rw [← hz, P.negLevel_map, P.negLevel_map]
    induction s using OnePoint.rec with
    | infty => rfl
    | coe v => exact congrArg (fun s => P.map W (z, s)) (congrArg OnePoint.some (neg_neg v))
  exact congrArg StableRep.cls e

/-- If `f'(q + r, y) = P(f(q, y), r)` (`q ∈ W - T'`, `r ∈ V`) then `ψ^V [f] = [f']`.
See more: Schwede, Global homotopy theory, (3.1.24).
Catalogue: ht-con-homomorphism-v-x-g-k-sh-v-x-g-k-x-s-v. -/
theorem psi_of_eq {V : 𝒰.indexingSet} (P : X.Pairing Z (∞ : OnePoint ↥V.1) (sphereAct V))
    (hP : P.IsSmash) {T T' : 𝒰.indexingSet} (hT : T'.1 = T.1 ⊔ V.1) (hTV : T.1 ⟂ V.1) {n : ℕ}
    {W : 𝒰.indexingSet}
    (f : X.StableRep H T' {y : Fin n → OnePoint ℝ | ∃ i, y i = ∞} (fun _ y => y) W)
    (f' : Z.StableRep H T {y : Fin n → OnePoint ℝ | ∃ i, y i = ∞} (fun _ y => y) W)
    (hf' : ∀ (p : ↥(W.1 ⊓ T.1ᗮ)) (q : ↥(W.1 ⊓ T'.1ᗮ)) (r : ↥V.1) y, (p : U) = q + r →
      f'.toFun (.some p, y) = P.map W (f.toFun (.some q, y), .some r)) :
    psi P hP H T T' hT hTV n f.cls = f'.cls := by
  have e : P.psiRep hT hTV f = f' := by
    refine StableRep.ext ?_
    ext ⟨p, y⟩
    induction p using OnePoint.rec with
    | infty => exact (f'.map_infty y).symm
    | coe p =>
      exact (hf' p _ _ y (congrArg Subtype.val (psiJoin_split hT hTV f.le p)).symm).symm
  exact congrArg StableRep.cls e

/-- `ψ^V` sends the zero class of `sh_V X` to the zero class of `X ∧ S^V`.
See more: Schwede, Global homotopy theory, (3.1.24).
Catalogue: ht-con-homomorphism-v-x-g-k-sh-v-x-g-k-x-s-v. -/
theorem psi_const {V : 𝒰.indexingSet} (P : X.Pairing Z (∞ : OnePoint ↥V.1) (sphereAct V))
    (hP : P.IsSmash) {T T' : 𝒰.indexingSet} (hT : T'.1 = T.1 ⊔ V.1) (hTV : T.1 ⟂ V.1) {n : ℕ}
    (W : 𝒰.indexingSet) (h : T'.1 ≤ W.1) (h' : T.1 ≤ W.1) :
    psi P hP H T T' hT hTV n
      (StableRep.const X H T' {y : Fin n → OnePoint ℝ | ∃ i, y i = ∞} (fun _ y => y) W h).cls =
      (StableRep.const Z H T _ (fun _ y => y) W h').cls :=
  psi_of_eq P hP hT hTV _ _ fun _ _ _ _ _ => (P.map_base W _).symm

section GroupLaw

variable {n : ℕ}

/-- At one level `W`, `[f] + [g]` is the class of the pinch sum `addAt f g`.
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
theorem cls_add_cls_same {W : 𝒰.indexingSet} (f g : X.SRep H T (n + 1) W) :
    f.cls + g.cls = (addAt f g).cls := by
  rw [← levelClass_mk f f.le, ← levelClass_mk g f.le, add_levelClass, cls_addAt]

/-- Composing with a map `φ : X ⟶ Y` commutes with the pinch sum of representatives.
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
theorem map_addAt {Y : GPrespectrum.{w, u, v} 𝒰} (φ : X ⟶ Y) {W : 𝒰.indexingSet}
    (f g : X.SRep H T (n + 1) W) : (addAt f g).map φ = addAt (f.map φ) (g.map φ) :=
  StableRep.ext (ContinuousMap.ext fun ⟨p, y⟩ => by
    obtain ⟨t, rfl⟩ := cubeQuot_surjective _ y
    show φ.toHom.map W (fromGenLoopFun _ (p, cubeQuot _ t)) = fromGenLoopFun _ (p, cubeQuot _ t)
    rw [fromGenLoopFun_apply, fromGenLoopFun_apply, transAt_apply, transAt_apply]
    split_ifs <;> rfl)

/-- A map `φ : X ⟶ Y` of `G`-prespectra induces an additive map on
`π^H_{n+1-dim T}`.
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
theorem StableClasses.map_add {Y : GPrespectrum.{w, u, v} 𝒰} (φ : X ⟶ Y)
    (x y : X.homotopyGroup H T (n + 1)) :
    StableClasses.map φ (x + y) = StableClasses.map φ x + StableClasses.map φ y := by
  induction x using Quot.ind with | mk f => ?_
  induction y using Quot.ind with | mk g => ?_
  obtain ⟨V, f⟩ := f; obtain ⟨V', g⟩ := g
  show StableClasses.map φ (f.cls + g.cls) =
    StableClasses.map φ f.cls + StableClasses.map φ g.cls
  rw [cls_add_cls, addRep, ← StableRep.cls_stab (W := indexSup V V') le_sup_left f,
    ← StableRep.cls_stab (W := indexSup V V') le_sup_right g]
  show ((addAt _ _).map φ).cls = ((f.stab _).map φ).cls + ((g.stab _).map φ).cls
  rw [map_addAt, cls_add_cls_same]

/-- The `ψ^V`-representative of a pinch sum is the pinch sum of the
`ψ^V`-representatives.
See more: Schwede, Global homotopy theory, (3.1.24).
Catalogue: ht-con-homomorphism-v-x-g-k-sh-v-x-g-k-x-s-v. -/
theorem psiRep_addAt {V : 𝒰.indexingSet} {P : X.Pairing Z (∞ : OnePoint ↥V.1) (sphereAct V)}
    {T' W : 𝒰.indexingSet} (hT : T'.1 = T.1 ⊔ V.1) (hTV : T.1 ⟂ V.1)
    (f g : X.SRep H T' (n + 1) W) :
    P.psiRep hT hTV (addAt f g) = addAt (P.psiRep hT hTV f) (P.psiRep hT hTV g) :=
  StableRep.ext (ContinuousMap.ext fun ⟨p, y⟩ => by
    obtain ⟨t, rfl⟩ := cubeQuot_surjective _ y
    induction p using OnePoint.rec with
    | infty => exact (StableRep.map_infty _ _).trans (StableRep.map_infty _ _).symm
    | coe p =>
      show P.map W (fromGenLoopFun _ (_, cubeQuot _ t), _) = fromGenLoopFun _ (_, cubeQuot _ t)
      rw [fromGenLoopFun_apply, fromGenLoopFun_apply, transAt_apply, transAt_apply]
      split_ifs <;> rfl)

/-- `ψ^V` is additive on `π^H_{n+1-dim T'}`.
See more: Schwede, Global homotopy theory, (3.1.24).
Catalogue: ht-con-homomorphism-v-x-g-k-sh-v-x-g-k-x-s-v. -/
theorem psi_add {V : 𝒰.indexingSet} (P : X.Pairing Z (∞ : OnePoint ↥V.1) (sphereAct V))
    (hP : P.IsSmash) (T' : 𝒰.indexingSet) (hT : T'.1 = T.1 ⊔ V.1) (hTV : T.1 ⟂ V.1)
    (x y : X.homotopyGroup H T' (n + 1)) :
    psi P hP H T T' hT hTV (n + 1) (x + y) =
      psi P hP H T T' hT hTV (n + 1) x + psi P hP H T T' hT hTV (n + 1) y := by
  induction x using Quot.ind with | mk f => ?_
  induction y using Quot.ind with | mk g => ?_
  obtain ⟨V₁, f⟩ := f; obtain ⟨V₂, g⟩ := g
  show psi P hP H T T' hT hTV (n + 1) (f.cls + g.cls) =
    psi P hP H T T' hT hTV (n + 1) f.cls + psi P hP H T T' hT hTV (n + 1) g.cls
  rw [cls_add_cls, addRep, ← StableRep.cls_stab (W := indexSup V₁ V₂) le_sup_left f,
    ← StableRep.cls_stab (W := indexSup V₁ V₂) le_sup_right g]
  show (P.psiRep hT hTV (addAt _ _)).cls =
    (P.psiRep hT hTV (f.stab _)).cls + (P.psiRep hT hTV (g.stab _)).cls
  rw [psiRep_addAt, cls_add_cls_same]

/-- The loop of `P ∘ (f + g ∧ S¹)` is the pinch of the loops of `P ∘ (f ∧ S¹)` and
`P ∘ (g ∧ S¹)` on the coordinate `n` of `I^{n+2}` (the one that carried the pinch of `f + g`).
See more: Schwede, Global homotopy theory, (3.1.29), definition preceding Proposition 3.1.30.
Catalogue: ht-def-suspension-isomorphism. -/
theorem Pairing.suspRep_addAt_toGenLoop (P : X.Pairing Z (∞ : OnePoint ℝ) fun _ s => s)
    {W : 𝒰.indexingSet} (f g : X.SRep H T (n + 1) W) :
    (P.suspRep (Fin.last (n + 1)) (addAt f g)).toGenLoop =
      GenLoop.transAt (Fin.last n).castSucc (P.suspRep (Fin.last (n + 1)) f).toGenLoop
        (P.suspRep (Fin.last (n + 1)) g).toGenLoop := by
  have e : ∀ (k : X.SRep H T (n + 1) W) (s : Fin (n + 2) → I) p,
      ((P.suspRep (Fin.last (n + 1)) k).toGenLoop s).1 p =
        P.map W (k.toFun (p, cubeQuot _ (Fin.init s)), circleQuot (s (Fin.last (n + 1)))) := by
    intro k s p
    show P.map W (k.toFun (p, Fin.removeNth (Fin.last (n + 1)) (cubeQuot _ s)), _) = _
    rw [Fin.removeNth_last]; rfl
  refine GenLoop.ext _ _ fun t => Subtype.ext (ContinuousMap.ext fun p => ?_)
  have hlast : ∀ v : I, Function.update t (Fin.last n).castSucc v (Fin.last (n + 1)) =
      t (Fin.last (n + 1)) := fun v => Function.update_of_ne (Fin.castSucc_lt_last _).ne' _ _
  rw [e]
  show P.map W (fromGenLoopFun _ (p, cubeQuot _ (Fin.init t)), _) = _
  rw [fromGenLoopFun_apply, transAt_apply, transAt_apply]
  split_ifs with h₁ h₂ h₂
  · rw [e, Fin.init_update_castSucc, hlast]; rfl
  · exact absurd h₁ h₂
  · exact absurd h₂ h₁
  · rw [e, Fin.init_update_castSucc, hlast]; rfl

/-- `[f] ↦ [P ∘ (f ∧ S¹)]`, the new circle last, is additive on `π^H_{n+1-dim T}`: the
pinch on coordinate `n` and on the last coordinate give the same sum
(`HomotopyGroup.transAt_indep`).
See more: Schwede, Global homotopy theory, (3.1.29), definition preceding Proposition 3.1.30.
Catalogue: ht-def-suspension-isomorphism. -/
theorem Pairing.classMap_add (P : X.Pairing Z (∞ : OnePoint ℝ) fun _ s => s)
    (x y : X.homotopyGroup H T (n + 1)) :
    P.classMap H T (n + 1) (Fin.last (n + 1)) (x + y) =
      P.classMap H T (n + 1) (Fin.last (n + 1)) x +
        P.classMap H T (n + 1) (Fin.last (n + 1)) y := by
  induction x using Quot.ind with | mk f => ?_
  induction y using Quot.ind with | mk g => ?_
  obtain ⟨V, f⟩ := f; obtain ⟨V', g⟩ := g
  show P.classMap H T (n + 1) (Fin.last (n + 1)) (f.cls + g.cls) =
    P.classMap H T (n + 1) (Fin.last (n + 1)) f.cls +
      P.classMap H T (n + 1) (Fin.last (n + 1)) g.cls
  rw [cls_add_cls, addRep, ← StableRep.cls_stab (W := indexSup V V') le_sup_left f,
    ← StableRep.cls_stab (W := indexSup V V') le_sup_right g]
  set f' := f.stab (W := indexSup V V') le_sup_left
  set g' := g.stab (W := indexSup V V') le_sup_right
  show (P.suspRep _ (addAt f' g')).cls = (P.suspRep _ f').cls + (P.suspRep _ g').cls
  have key : hmk (P.suspRep (Fin.last (n + 1)) (addAt f' g')) =
      hmk (addAt (P.suspRep (Fin.last (n + 1)) f') (P.suspRep (Fin.last (n + 1)) g')) := by
    unfold hmk
    rw [P.suspRep_addAt_toGenLoop, addAt, toGenLoop_fromGenLoop]
    exact HomotopyGroup.transAt_indep _ _ _
  rw [cls_add_cls_same, ← levelClass_mk _ f'.le, key, levelClass_mk]

/-- The suspension map `- ∧ S¹ : π^H_{n+1-dim T}(X) → π^H_{n+2-dim T}(X ∧ S¹)` is additive for the
pinch sums: `([x] + [y]) ∧ S¹ = [x] ∧ S¹ + [y] ∧ S¹`.
See more: Schwede, Global homotopy theory, (3.1.29), definition preceding Proposition 3.1.30.
Catalogue: ht-def-suspension-isomorphism. -/
theorem suspensionMap_add [LocallyCompactSpace G] (x y : X.homotopyGroup H T (n + 1)) :
    suspensionMap X H T (n + 1) (x + y) =
      suspensionMap X H T (n + 1) x + suspensionMap X H T (n + 1) y :=
  (suspPair X).classMap_add x y

/-- The loop map `α : π^H_{n+1-dim T}(ΩX) → π^H_{n+2-dim T}(X)` is additive for the pinch sums:
`α([x] + [y]) = α[x] + α[y]`.
See more: Schwede, Global homotopy theory, (3.1.28), definition preceding Proposition 3.1.30.
Catalogue: ht-def-loop-isomorphism. -/
theorem loopMap_add (x y : X.loop.homotopyGroup H T (n + 1)) :
    loopMap X H T (n + 1) (x + y) = loopMap X H T (n + 1) x + loopMap X H T (n + 1) y :=
  (loopEval X).classMap_add x y

/-- On `π^H_{n+2-dim T}(X)` the pinch sums of two representatives at one level, in either order,
have the same class: `[f + g] = [g + f]`, `+` the pinch on the last `S¹`-coordinate.
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
theorem cls_addAt_comm {W : 𝒰.indexingSet} (f g : X.SRep H T (n + 2) W) :
    (addAt f g).cls = (addAt g f).cls := by
  rw [← cls_add_cls_same, ← cls_add_cls_same]
  exact add_comm _ _

end GroupLaw

/-- The sum of the classes of two representatives at one level is the class of their pinch sum
on the last `S¹`-coordinate: `f` on `t_last ≤ 1/2`, then `g`, in `I`-coordinates of `S¹ = I/∂I`.
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
theorem cls_add_cls_eq_pinch {n : ℕ} {W : 𝒰.indexingSet} (f g : X.SRep H T (n + 1) W) :
    f.cls + g.cls = (addAt f g).cls ∧ ∀ p (t : Fin (n + 1) → I),
      (addAt f g).toFun (p, cubeQuot _ t) =
        if (t (Fin.last n) : ℝ) ≤ 1 / 2
        then f.toFun (p, cubeQuot _ (Function.update t (Fin.last n)
          (Set.projIcc 0 1 zero_le_one (2 * t (Fin.last n)))))
        else g.toFun (p, cubeQuot _ (Function.update t (Fin.last n)
          (Set.projIcc 0 1 zero_le_one (2 * t (Fin.last n) - 1)))) := by
  refine ⟨cls_add_cls_same f g, fun p t => ?_⟩
  show fromGenLoopFun _ (p, cubeQuot _ t) = _
  rw [fromGenLoopFun_apply, transAt_apply]
  split_ifs <;> rfl

/-- The class of a representative plus the zero class is its class (zero is the constant map).
See more: Schwede, Global homotopy theory, p. 240, prose (in the proof of Proposition 3.1.25).
Catalogue: ht-def-equivariant-stable-homotopy-classes-of-maps-indexed-by-a-spa. -/
theorem cls_add_constRep {n : ℕ} {W : 𝒰.indexingSet} (f : X.SRep H T (n + 1) W) :
    f.cls + (constRep (X := X) (H := H) (m := n + 1) f.le).cls = f.cls := by
  have e : (constRep (X := X) (H := H) (m := n + 1) f.le).cls = 0 := by
    rw [← stab_constRep (X := X) (H := H) (m := n + 1) f.le le_rfl, StableRep.cls_stab]; rfl
  rw [e, add_zero]

/-- `ε_V : π^H_k(X ∧ S^V) → π^H_k(X ∧ S^V)` is a homomorphism of groups.
See more: Schwede, Global homotopy theory, p. 240, prose.
Catalogue: ht-con-involution-v-on-g-k-x-s-v-induced-by-the-negative-map-of-s-v. -/
theorem epsilon_addMonoidHom {V : 𝒰.indexingSet}
    (P : X.Pairing Z (∞ : OnePoint ↥V.1) (sphereAct V)) (hP : P.IsSmash) (n : ℕ) :
    ∃ φ : Z.homotopyGroup H T (n + 1) →+ Z.homotopyGroup H T (n + 1),
      ⇑φ = epsilon P hP H T (n + 1) :=
  ⟨AddMonoidHom.mk' _ (StableClasses.map_add (P.negMap hP)), rfl⟩

/-- `ψ^V : π^H_k(sh_V X) → π^H_k(X ∧ S^V)` is a homomorphism of groups.
See more: Schwede, Global homotopy theory, (3.1.24).
Catalogue: ht-con-homomorphism-v-x-g-k-sh-v-x-g-k-x-s-v. -/
theorem psi_addMonoidHom {V : 𝒰.indexingSet}
    (P : X.Pairing Z (∞ : OnePoint ↥V.1) (sphereAct V)) (hP : P.IsSmash) (T T' : 𝒰.indexingSet)
    (hT : T'.1 = T.1 ⊔ V.1) (hTV : T.1 ⟂ V.1) (n : ℕ) :
    ∃ φ : X.homotopyGroup H T' (n + 1) →+ Z.homotopyGroup H T (n + 1),
      ⇑φ = psi P hP H T T' hT hTV (n + 1) :=
  ⟨AddMonoidHom.mk' _ (psi_add P hP T' hT hTV), rfl⟩

section FixedLine

variable {T' T'' : 𝒰.indexingSet} {m n : ℕ}

/-- For every fixed line the bijection `π^H(S¹ ∧ A/B; sh_{T'} X) → π^H(A/B; sh_T X)` is additive,
from the pinch sum of the circle to the group structure of a general `A/B`: the group structure does
not depend on the lines by which it is defined. -/
theorem StableClasses.lineJoin_consOne_add (L : LineData T T') (x y : X.cubeClasses H T' B a 1) :
    letI := StableClasses.addCommGroup X H T B a
    StableClasses.lineJoin L (consOne B a) (x + y) =
      StableClasses.lineJoin L (consOne B a) x + StableClasses.lineJoin L (consOne B a) y :=
  ((StableClasses.add_eq_lineSum L _ _).trans (lineSum_lineJoin L x y)).symm

/-- `π^H(A/B; -)` is a functor to abelian groups: a map of `G`-prespectra induces a homomorphism,
for every based space `A/B`. -/
theorem StableClasses.map_add_general {Y : GPrespectrum.{w, u, v} 𝒰} (φ : X ⟶ Y)
    (x y : X.StableClasses H T B a) :
    letI := StableClasses.addCommGroup X H T B a
    letI := StableClasses.addCommGroup Y H T B a
    StableClasses.map φ (x + y) = StableClasses.map φ x + StableClasses.map φ y := by
  obtain ⟨T', L⟩ := nonempty_lineData T
  rw [StableClasses.add_eq_lineSum L, StableClasses.add_eq_lineSum L, StableClasses.map_lineSum]

/-- On the homotopy groups the group structure of the pinch sums in the last circle coordinate is
the group structure of a general `A/B`. -/
theorem addGroup_homotopyGroup_eq :
    (instAddGroupHomotopyGroup : AddGroup (X.homotopyGroup H T (n + 1))) =
      (StableClasses.addCommGroup X H T {y : Fin (n + 1) → OnePoint ℝ | ∃ i, y i = ∞}
        fun _ y => y).toAddGroup := by
  obtain ⟨T', L⟩ := nonempty_lineData T
  exact AddGroup.ext (funext fun x => funext fun y => (homotopyGroup_add_eq_lineSum L x y).trans
    (StableClasses.add_eq_lineSum L x y).symm)

/-- The pinch sum of two representatives in the last circle coordinate represents the sum of their
classes along every fixed line. -/
theorem addRep_eq_lineSum (L : LineData T T') {V V' : 𝒰.indexingSet} (f : X.SRep H T (n + 1) V)
    (g : X.SRep H T (n + 1) V') : addRep f g = lineSum L f.cls g.cls :=
  homotopyGroup_add_eq_lineSum L f.cls g.cls

/-- The group structures of the pinch sums in the different circle coordinates agree. -/
theorem cubeAddGroupAt_eq (i j : Fin m) :
    cubeAddGroupAt X H T B a i = cubeAddGroupAt X H T B a j :=
  AddGroup.ext (funext fun x => funext fun y => addAtCls_eq i j x y)

/-- For every fixed line the bijection `π_1(sh_{T'} X) → π_0(sh_T X)` is additive, from the pinch
sum of the circle to the group structure of `π_0`. -/
theorem StableClasses.lineJoin_consFin_zero_add (L : LineData T T')
    (x y : X.homotopyGroup H T' 1) :
    StableClasses.lineJoin L (consFin 0) (x + y) =
      StableClasses.lineJoin L (consFin 0) x + StableClasses.lineJoin L (consFin 0) y :=
  (StableClasses.lineJoin_consFin_add_eq_lineSum L x y).trans
    (StableClasses.add_eq_lineSum L _ _).symm

/-- With at least two circle coordinates the pinch sum in any of them is commutative. -/
theorem cubeAddGroupAt_add_comm (i : Fin (n + 2)) (x y : X.cubeClasses H T B a (n + 2)) :
    (cubeAddGroupAt X H T B a i).add x y = (cubeAddGroupAt X H T B a i).add y x := by
  show addAtCls i x y = addAtCls i y x
  rw [addAtCls_eq i (Fin.last (n + 1)), addAtCls_eq i (Fin.last (n + 1))]
  exact add_comm (G := X.cubeClasses H T B a (n + 2)) x y

/-- The constant maps represent zero. -/
theorem StableRep.cls_eq_zero {W : 𝒰.indexingSet} (f : X.StableRep H T B a W)
    (hf : ∀ z, f.toFun z = X.base W) :
    letI := StableClasses.addCommGroup X H T B a
    f.cls = 0 := by
  let := StableClasses.addCommGroup X H T B a
  obtain ⟨T', L⟩ := nonempty_lineData T
  have hl : W.1 ≤ (indexSup W T').1 := le_sup_left
  have hr : T'.1 ≤ (indexSup W T').1 := le_sup_right
  have h : f.cls = StableClasses.lineJoin L (consOne B a) (zeroCls X H T' B a 1) := by
    rw [← StableRep.cls_stab hl f, zeroCls_eq hr]
    refine congrArg StableRep.cls (StableRep.ext (ContinuousMap.ext fun ⟨p, y⟩ => ?_))
    induction p using OnePoint.rec with
    | infty => rfl
    | coe p =>
      refine Eq.trans (?_ : _ = X.base (indexSup W T')) rfl
      rw [StableRep.stab_apply hl f p _ _
        (congrArg Subtype.val (stabJoin_split f.le hl p)).symm, hf]
      exact X.structureMap_base _ _ _ _
  have h2 : f.cls + f.cls = f.cls := by
    rw [StableClasses.add_eq_lineSum L, h, lineSum_lineJoin]
    exact congrArg _ (add_zero (M := X.cubeClasses H T' B a 1) _)
  exact left_eq_add.1 h2.symm

/-- The pinch sum with the constant representative changes no class. -/
theorem cls_add_constCube {W : 𝒰.indexingSet} (f : X.CRep H T B a (n + 1) W) :
    f.cls + (constCube f.le : X.CRep H T B a (n + 1) W).cls = f.cls := by
  rw [← zeroCls_eq f.le]
  exact add_zero (M := X.cubeClasses H T B a (n + 1)) _

/-- `StableRep.ofLoops` is the inverse of reading the loops of a representative. -/
theorem StableRep.eq_ofLoops_iff (i : Fin m) {W : 𝒰.indexingSet} (hTW : T.1 ≤ W.1)
    {γ : OnePoint ↥(W.1 ⊓ T.1ᗮ) × ((Fin m → OnePoint ℝ) × A) → Path (X.base W) (X.base W)}
    (hγ : Continuous fun x : _ × I => γ x.1 x.2) (hp : ∀ t, IsPinchFun X H T B a i W fun z => γ z t)
    (f : X.CRep H T B a m W) :
    f = StableRep.ofLoops i hTW γ hγ hp ↔
      ∀ p c y t, f.toFun (p, (Function.update c i (circleQuot t), y)) = γ (p, (c, y)) t := by
  constructor
  · rintro rfl p c y t
    rw [StableRep.ofLoops_apply _ _ _ t (Function.update_self i _ c).symm]
    exact (hp t).update _ _ _ _
  · intro h
    refine StableRep.ext (ContinuousMap.ext fun ⟨p, c, y⟩ => ?_)
    obtain ⟨t, ht⟩ := circleQuot_surjective (c i)
    rw [StableRep.ofLoops_apply p c y t ht, ← h, ht, Function.update_eq_self]

/-- The representative of the split-off line reads the circle coordinate on the line, and the class
of the split-off line is the one that joins to the given class. -/
theorem StableClasses.lineSplit_eq_iff {A' : Type*} [TopologicalSpace A'] {B' : Set A'}
    {a' : G → A' → A'} (L : LineData T T') (κ : ConsData B a B' a') (x : X.StableClasses H T B a)
    (y : X.StableClasses H T' B' a') :
    StableClasses.lineSplit L κ x = y ↔ StableClasses.lineJoin L κ y = x :=
  (lineEquiv L κ).symm_apply_eq.trans eq_comm

/-- The representative of the split-off line is `(q, (s, y)) ↦ f(q + s v₀, y)`, with `s v₀` the
point of the line with coordinate `s`. -/
theorem StableRep.lineSplit_coe {A' : Type*} [TopologicalSpace A'] {B' : Set A'}
    {a' : G → A' → A'} (L : LineData T T') (κ : ConsData B a B' a') {W : 𝒰.indexingSet}
    (hW : T'.1 ≤ W.1) (f : X.StableRep H T B a W) (q : ↥(W.1 ⊓ T'.1ᗮ)) (s : ℝ) (y : A)
    (p : ↥(W.1 ⊓ T.1ᗮ)) (hp : (p : U) = q + L.e.symm s) :
    (f.lineSplit L κ hW).toFun (.some q, κ.κ (.some s, y)) = f.toFun (.some p, y) := by
  show f.toFun (linePhi L κ hW (.some q, κ.κ (.some s, y))) = _
  rw [linePhi_coe]
  exact congrArg (fun z => f.toFun (.some z, y)) (Subtype.ext hp.symm)

/-- A representative over `T' = T ⊕ ℝ v₀` is joined to `(q + r, y) ↦ g(q, (e r, y))`. -/
theorem StableRep.lineJoin_coe {A' : Type*} [TopologicalSpace A'] {B' : Set A'}
    {a' : G → A' → A'} (L : LineData T T') (κ : ConsData B a B' a') {W : 𝒰.indexingSet}
    (g : X.StableRep H T' B' a' W) (q : ↥(W.1 ⊓ T'.1ᗮ)) (r : ↥L.V.1) (y : A)
    (p : ↥(W.1 ⊓ T.1ᗮ)) (hp : (p : U) = q + r) :
    (g.lineJoin L κ).toFun (.some p, y) = g.toFun (.some q, κ.κ (.some (L.e r), y)) := by
  rw [StableRep.lineJoin_apply, psiSplit_eq L.hT L.hTV g.le p q r hp]

/-- A pinch function in the circle coordinate `i` is a representative for `S^m ∧ A/B`, read off the
other coordinates: the loops that the pinch sum joins run in the space of these maps. -/
theorem isPinchFun_iff_exists_rep {i : Fin (m + 1)} {W : 𝒰.indexingSet} (hTW : T.1 ≤ W.1)
    {h : OnePoint ↥(W.1 ⊓ T.1ᗮ) × ((Fin (m + 1) → OnePoint ℝ) × A) → X.space W} :
    IsPinchFun X H T B a i W h ↔
      ∃ f : X.CRep H T B a m W, ∀ p c y, h (p, (c, y)) = f.toFun (p, (i.removeNth c, y)) := by
  constructor
  · intro hp
    have hc : Continuous fun c : Fin m → OnePoint ℝ =>
        (i.insertNth ∞ c : Fin (m + 1) → OnePoint ℝ) :=
      Continuous.finInsertNth i continuous_const continuous_id
    have key : ∀ p (c : Fin (m + 1) → OnePoint ℝ) y,
        h (p, (c, y)) = h (p, (i.insertNth ∞ (i.removeNth c), y)) := fun p c y => by
      rw [← hp.update p c y ∞, Fin.insertNth_removeNth]
    refine ⟨⟨hTW, ⟨fun x => h (x.1, (i.insertNth ∞ x.2.1, x.2.2)), hp.continuous.comp
      (continuous_fst.prodMk ((hc.comp continuous_snd.fst).prodMk continuous_snd.snd))⟩,
      fun _ => hp.infty _, ?_, fun g hg p q c hq => hp.act g hg p q _ _ hq⟩, key⟩
    rintro p ⟨c, y⟩ (⟨j, hj⟩ | hy)
    · exact hp.base _ _ _ (.inl ⟨i.succAbove j, i.succAbove_ne j, by
        rw [Fin.insertNth_apply_succAbove]; exact hj⟩)
    · exact hp.base _ _ _ (.inr hy)
  · rintro ⟨f, hf⟩
    obtain rfl : h = fun z => f.toFun (z.1, (i.removeNth z.2.1, z.2.2)) :=
      funext fun ⟨p, c, y⟩ => hf p c y
    refine ⟨f.toFun.continuous.comp (continuous_fst.prodMk ((continuous_pi fun j =>
      (continuous_apply (i.succAbove j)).comp continuous_snd.fst).prodMk continuous_snd.snd)),
      fun p c y s => ?_, fun _ => f.map_infty _, fun p c y hcy => f.map_base _ _ ?_,
      fun g hg p q c y hq => f.map_act g hg p q (i.removeNth c, y) hq⟩
    · simp only [Fin.removeNth_update]
    · rcases hcy with ⟨j, hj, hc⟩ | hy
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        exact .inl ⟨k, hc⟩
      · exact .inr hy

/-- The quotient map `I → S¹` at an inner point. -/
theorem circleQuot_of_mem (t : I) (h : 2 * (t : ℝ) - 1 ∈ Set.Ioo (-1 : ℝ) 1) :
    circleQuot t = .some ((2 * (t : ℝ) - 1) / (1 - |2 * (t : ℝ) - 1|)) := by
  simp only [circleQuot, ContinuousMap.coe_mk, collapse]
  rw [dif_pos h, iooHomeo_some, orderIsoIooNegOneOne]
  rfl

/-- Reversing the time of the quotient map `I → S¹` is the reflection of the circle. -/
theorem circleQuot_symm (t : I) : circleQuot (σ t) = circleNeg (circleQuot t) := by
  by_cases h : 2 * (t : ℝ) - 1 ∈ Set.Ioo (-1 : ℝ) 1
  · have e : 2 * ((σ t : I) : ℝ) - 1 = -(2 * (t : ℝ) - 1) := by rw [coe_symm_eq]; ring
    have h' : 2 * ((σ t : I) : ℝ) - 1 ∈ Set.Ioo (-1 : ℝ) 1 := by
      rw [e]; exact ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [circleQuot_of_mem t h, circleQuot_of_mem _ h', e, abs_neg, neg_div]
    rfl
  · have e : ¬ 2 * ((σ t : I) : ℝ) - 1 ∈ Set.Ioo (-1 : ℝ) 1 := fun h' => h (by
      rw [coe_symm_eq] at h'
      exact ⟨by linarith [h'.2], by linarith [h'.1]⟩)
    simp only [circleQuot, ContinuousMap.coe_mk, collapse]
    rw [dif_neg h, dif_neg e, iooHomeo_infty]
    rfl

/-- The inverse of a class of homotopy groups is the class with the last circle coordinate
reflected. -/
theorem neg_cls_eq {W : 𝒰.indexingSet} (f f' : X.SRep H T (n + 1) W)
    (hf : ∀ p y, f'.toFun (p, y) =
      f.toFun (p, Function.update y (Fin.last n) (circleNeg (y (Fin.last n))))) :
    -f.cls = f'.cls := by
  refine congrArg StableRep.cls (?_ : negAt f = f')
  refine StableRep.ext (ContinuousMap.ext fun ⟨p, y⟩ => ?_)
  obtain ⟨t, rfl⟩ := cubeQuot_surjective _ y
  rw [hf]
  show fromGenLoopFun _ (p, cubeQuot _ t) = _
  rw [fromGenLoopFun_apply, symmAt_apply, StableRep.toGenLoop_apply]
  refine congrArg (fun c => f.toFun (p, c)) (funext fun j => ?_)
  show circleQuot (if j = Fin.last n then σ (t (Fin.last n)) else t j) = _
  by_cases hj : j = Fin.last n
  · subst hj
    rw [if_pos rfl, Function.update_self, circleQuot_symm]
    rfl
  · rw [if_neg hj, Function.update_of_ne hj]
    rfl

end FixedLine

end CoordinateFree.GPrespectrum

namespace CoordinateFree.GPrespectrum

section SuspensionInjective

variable {G : Type w} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] {U : Type u}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}
  {X : GPrespectrum.{w, u, v} 𝒰} {H : Subgroup G} {T : 𝒰.indexingSet} {n : ℕ}

/-- Suspension commutes with stabilisation. -/
theorem stab_suspRep {V W : 𝒰.indexingSet} (h : V.1 ≤ W.1) (f : X.SRep H T n V) :
    ((suspPair X).suspRep (Fin.last n) f).stab h =
      (suspPair X).suspRep (Fin.last n) (f.stab h) :=
  StableRep.ext (ContinuousMap.ext fun ⟨p, y⟩ => by
    induction p using OnePoint.rec with
    | infty => exact (StableRep.map_infty _ _).trans (StableRep.map_infty _ _).symm
    | coe p =>
      have hp : (p : U) = (stabSplit f.le h p).1 + (stabSplit f.le h p).2 :=
        (congrArg Subtype.val (stabJoin_split f.le h p)).symm
      rw [StableRep.stab_apply h _ p _ _ hp]
      show _ = suspMk X W ((f.stab h).toFun (.some p, _), _)
      rw [StableRep.stab_apply h f p _ _ hp]
      rfl)

/-- The level map `X_W ∧ S¹ → X_{W'}` of a fixed line `W' = W ⊕ V`:
`x ∧ s ↦ σ(x, s)`. -/
def deloop {W W' : 𝒰.indexingSet} (L : LineData W W') :
    C(X.suspension.space W, X.space W') :=
  let σL : C(X.space W × OnePoint ℝ, X.space W') :=
    (X.structureMap W W' (L.hT ▸ le_sup_left)).comp ⟨fun q => (q.1,
      lineSmash L le_rfl (.some 0, L.e.symm.onePointCongr q.2)), continuous_fst.prodMk
        ((lineSmash L le_rfl).continuous.comp (continuous_const.prodMk
          (L.e.symm.onePointCongr.continuous.comp continuous_snd)))⟩
  have hb : ∀ q : X.space W × OnePoint ℝ, (q.1 = X.base W ∨ q.2 = ∞) →
      σL q = X.base W' := by
    rintro ⟨x, s⟩ (e | e)
    · cases e; exact X.structureMap_base _ _ _ _
    · cases e
      show X.structureMap W W' _ (x, lineSmash L le_rfl (.some 0, ∞)) = _
      rw [lineSmash_infty_right]
      exact X.structureMap_infty _ _ _ _
  { toFun := Quot.lift σL fun q q' h => (hb q h.1).trans (hb q' h.2).symm
    continuous_toFun := (suspMk_isQuotientMap W).continuous_iff.2 σL.continuous }

theorem deloop_act {W W' : 𝒰.indexingSet} (L : LineData W W') (g : G)
    (z : X.suspension.space W) :
    deloop L (X.suspension.act W g z) = X.act W' g (deloop L z) := by
  induction z using Quot.ind with
  | mk q =>
    obtain ⟨x, s⟩ := q
    show X.structureMap W W' _ (X.act W g x, lineSmash L le_rfl (.some 0, L.e.symm.onePointCongr s))
      = X.act W' g (X.structureMap W W' _ (x, lineSmash L le_rfl (.some 0, L.e.symm.onePointCongr s)))
    induction s using OnePoint.rec with
    | infty =>
      rw [show lineSmash L le_rfl (OnePoint.some 0, L.e.symm.onePointCongr ∞) = ∞ from
        lineSmash_infty_right L _ _, X.structureMap_infty, X.structureMap_infty, X.act_base]
    | coe r =>
      exact X.structureMap_act W W' _ g x _ _
        (by show (0 : U) + L.e.symm r = 𝒰.act g ((0 : U) + L.e.symm r)
            rw [zero_add, L.fix g _ (L.e.symm r).2])

theorem deloop_base {W W' : 𝒰.indexingSet} (L : LineData W W') :
    deloop L (X.suspension.base W) = X.base W' :=
  X.structureMap_base _ _ _ _

theorem mem_inf_orthogonal_of_line {W W' : 𝒰.indexingSet} (L : LineData W W')
    (q : ↥(W'.1 ⊓ (indexSup T L.V).1ᗮ)) : (q : U) ∈ W.1 ⊓ T.1ᗮ := by
  refine ⟨?_, Submodule.orthogonal_le (le_sup_left : T.1 ≤ (indexSup T L.V).1) q.2.2⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (L.hT ▸ q.2.1 : (q : U) ∈ W.1 ⊔ L.V.1)
  have hqb : inner ℝ b (q : U) = 0 := Submodule.inner_right_of_mem_orthogonal
    ((le_sup_right : L.V.1 ≤ (indexSup T L.V).1) hb) q.2.2
  rw [← hab, inner_add_right, Submodule.isOrtho_iff_inner_eq.1 L.hTV.symm b hb a ha,
    zero_add, inner_self_eq_zero] at hqb
  rw [← hab, hqb, add_zero]
  exact ha

/-- For a line `W' = W ⊕ V` and `T ≤ W`, the identification `W' - (T ⊕ V) = W - T`. -/
def lineComplEquiv {W W' : 𝒰.indexingSet} (L : LineData W W') (hT : T.1 ≤ W.1) :
    ↥(W'.1 ⊓ (indexSup T L.V).1ᗮ) ≃ₜ ↥(W.1 ⊓ T.1ᗮ) where
  toFun q := ⟨q, mem_inf_orthogonal_of_line L q⟩
  invFun p := ⟨p, (L.hT ▸ le_sup_left : W.1 ≤ W'.1) p.2.1, by
    rw [show (indexSup T L.V).1 = T.1 ⊔ L.V.1 from rfl, ← Submodule.inf_orthogonal]
    exact ⟨p.2.2, L.hTV.le p.2.1⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- The suspension map is injective. -/
theorem suspensionMap_injective (X : GPrespectrum.{w, u, v} 𝒰) (H : Subgroup G)
    (T : 𝒰.indexingSet) (n : ℕ) : Function.Injective (suspensionMap X H T n) := by
  intro c c'
  induction c using Quot.ind with | mk f => ?_
  induction c' using Quot.ind with | mk f' => ?_
  obtain ⟨V₁, f⟩ := f
  obtain ⟨V₂, f'⟩ := f'
  intro e
  obtain ⟨W, h, h', hh⟩ := (StableRep.cls_eq_cls_iff _ _).1
    (e : ((suspPair X).suspRep (Fin.last n) f).cls = ((suspPair X).suspRep (Fin.last n) f').cls)
  replace hh : (((suspPair X).suspRep (Fin.last n) f).stab h).Homot
      (((suspPair X).suspRep (Fin.last n) f').stab h') := hh
  rw [stab_suspRep, stab_suspRep] at hh
  show f.cls = f'.cls
  rw [← StableRep.cls_stab h f, ← StableRep.cls_stab h' f']
  generalize f.stab h = k, f'.stab h' = k' at hh ⊢
  obtain ⟨W', L⟩ := someLine W
  let T' : 𝒰.indexingSet := indexSup T L.V
  let L₁ : LineData T T' :=
    ⟨L.V, rfl, Submodule.IsOrtho.mono_left k.le L.hTV, L.e, L.fix⟩
  have hW : W.1 ≤ W'.1 := L.hT ▸ le_sup_left
  have hV : L.V.1 ≤ W'.1 := L.hT ▸ le_sup_right
  have hT' : T'.1 ≤ W'.1 := sup_le (k.le.trans hW) hV
  suffices hs : ((k.stab hW).lineSplit L₁ (consFin n) hT').Homot
      ((k'.stab hW).lineSplit L₁ (consFin n) hT') by
    rw [← StableRep.cls_stab hW k, ← StableRep.cls_stab hW k']
    refine (lineEquiv (X := X) (H := H) L₁ (consFin n)).symm.injective ?_
    show StableClasses.lineSplit L₁ (consFin n) (k.stab hW).cls =
      StableClasses.lineSplit L₁ (consFin n) (k'.stab hW).cls
    rw [StableClasses.lineSplit_cls L₁ _ hT', StableClasses.lineSplit_cls L₁ _ hT']
    exact hs.cls_eq
  obtain ⟨F, h0, h1, hi, hb, ha⟩ := hh
  let c : ↥(W'.1 ⊓ T'.1ᗮ) ≃ₜ ↥(W.1 ⊓ T.1ᗮ) := lineComplEquiv L k.le
  let G₀ : C(I × (OnePoint ↥(W'.1 ⊓ T'.1ᗮ) × (Fin (n + 1) → OnePoint ℝ)), X.space W') :=
    (deloop L).comp (F.comp ⟨fun x => (x.1, (c.onePointCongr x.2.1,
      Fin.snoc (Fin.tail x.2.2) (x.2.2 0))), continuous_fst.prodMk
        ((c.onePointCongr.continuous.comp continuous_snd.fst).prodMk
          (Continuous.finSnoc (continuous_pi fun _ => (continuous_apply _).comp continuous_snd.snd)
            ((continuous_apply 0).comp continuous_snd.snd)))⟩)
  have key : ∀ (k : X.SRep H T n W) (q : ↥(W'.1 ⊓ T'.1ᗮ)) (y : Fin (n + 1) → OnePoint ℝ),
      ((k.stab hW).lineSplit L₁ (consFin n) hT').toFun (.some q, y) =
        deloop L (((suspPair X).suspRep (Fin.last n) k).toFun
          (.some (c q), Fin.snoc (Fin.tail y) (y 0))) := by
    intro k q y
    obtain ⟨⟨s, z⟩, rfl⟩ := (consFin (G := G) n).κ.surjective y
    have hsr : ((suspPair X).suspRep (Fin.last n) k).toFun (.some (c q), Fin.snoc z s) =
        suspMk X W (k.toFun (.some (c q), z), s) := by
      show suspMk X W (k.toFun (.some (c q), Fin.removeNth (Fin.last n)
        (Fin.snoc z s : Fin (n + 1) → OnePoint ℝ)),
          (Fin.snoc z s : Fin (n + 1) → OnePoint ℝ) (Fin.last n)) = _
      rw [Fin.removeNth_last, Fin.init_snoc, Fin.snoc_last]
    rw [consFin_apply, Fin.tail_cons, Fin.cons_zero, hsr, ← consFin_apply (G := G)]
    show (k.stab hW).toFun (linePhi L₁ (consFin n) hT' (.some q, (consFin n).κ (s, z))) =
      deloop L (suspMk X W (k.toFun (.some (c q), z), s))
    induction s using OnePoint.rec with
    | infty =>
      rw [linePhi_infty]
      refine (StableRep.map_infty _ _).trans ?_
      show _ = X.structureMap W W' _ (_, lineSmash L le_rfl (.some 0, ∞))
      rw [lineSmash_infty_right, X.structureMap_infty]
    | coe r =>
      rw [linePhi_coe]
      exact StableRep.stab_apply hW k _ (c q) (psiJoin L.hT L.hTV le_rfl (0, L.e.symm r))
        (by show (q : U) + L.e.symm r = (q : U) + ((0 : U) + L.e.symm r); rw [zero_add]) z
  have hsuspinf : ∀ (y : Fin (n + 1) → OnePoint ℝ) (t), F (t, (∞, y)) = X.suspension.base W :=
    fun y t => hi t y
  refine ⟨G₀, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨q, y⟩
    show deloop L (F (0, (c.onePointCongr q, _))) = _
    rw [h0]
    induction q using OnePoint.rec with
    | infty =>
      refine Eq.trans ?_ (StableRep.map_infty _ y).symm
      refine (congrArg (deloop L) (StableRep.map_infty _ _)).trans (deloop_base L)
    | coe q => exact (key k q y).symm
  · intro q y
    show deloop L (F (1, (.some (c q), _))) = _
    rw [h1, key]
  · intro t y
    show deloop L (F (t, (∞, _))) = _
    rw [hsuspinf, deloop_base]
  · rintro t q y ⟨i, hi'⟩
    show deloop L (F (t, (c.onePointCongr q, _))) = _
    rw [hb t _ _ ?_, deloop_base]
    induction i using Fin.cases with
    | zero => exact ⟨Fin.last n, (Fin.snoc_last _ _).trans hi'⟩
    | succ j => exact ⟨j.castSucc, (Fin.snoc_castSucc (α := fun _ => OnePoint ℝ) _ _ _).trans hi'⟩
  · intro t g hg p q y hpq
    show deloop L (F (t, (.some (c q), _))) = X.act W' g (deloop L (F (t, (.some (c p), _))))
    rw [← deloop_act, ha t g hg (c p) (c q) _ hpq]

/-- The family of plane reflections from `(a, s) ↦ (a, -s)` to `(a, s) ↦ (s, a)`. -/
def planeRefl (z : I × (ℝ × ℝ)) : ℝ × ℝ :=
  (Real.cos (Real.pi / 2 * z.1) * z.2.1 + Real.sin (Real.pi / 2 * z.1) * z.2.2,
    Real.sin (Real.pi / 2 * z.1) * z.2.1 - Real.cos (Real.pi / 2 * z.1) * z.2.2)

theorem continuous_planeRefl : Continuous planeRefl := by unfold planeRefl; fun_prop

theorem planeRefl_planeRefl (t : I) (p : ℝ × ℝ) : planeRefl (t, planeRefl (t, p)) = p := by
  have h := Real.sin_sq_add_cos_sq (Real.pi / 2 * t)
  refine Prod.ext ?_ ?_ <;> simp only [planeRefl]
  · linear_combination p.1 * h
  · linear_combination p.2 * h

/-- `planeRefl` on the one-point compactification of the plane, jointly continuous. -/
def planeReflExt : C(I × OnePoint (ℝ × ℝ), OnePoint (ℝ × ℝ)) :=
  ⟨fun z => OnePoint.prodLift planeRefl (OnePoint.some z.1, z.2),
    (OnePoint.continuous_prodLift continuous_planeRefl fun K hK => by
      have e : planeRefl ⁻¹' K =
          (fun z : I × (ℝ × ℝ) => (z.1, planeRefl z)) '' (Set.univ ×ˢ K) := by
        ext ⟨t, p⟩
        constructor
        · exact fun h => ⟨(t, planeRefl (t, p)), ⟨Set.mem_univ _, h⟩,
            Prod.ext rfl (planeRefl_planeRefl t p)⟩
        · rintro ⟨⟨t', q⟩, ⟨-, hq⟩, h⟩
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
          show planeRefl (t', planeRefl (t', q)) ∈ K
          rwa [planeRefl_planeRefl]
      rw [e]
      exact (isCompact_univ.prod hK).image
        (continuous_fst.prodMk continuous_planeRefl)).comp
      ((OnePoint.continuous_coe.comp continuous_fst).prodMk continuous_snd)⟩

theorem planeReflExt_infty (t : I) : planeReflExt (t, ∞) = ∞ :=
  rfl

theorem onePointProd_wedge {x : OnePoint ℝ × OnePoint ℝ} (h : x.1 = ∞ ∨ x.2 = ∞) :
    onePointProd ℝ ℝ x = ∞ := by
  obtain ⟨a, s⟩ := x
  induction a using OnePoint.rec <;> induction s using OnePoint.rec <;> simp_all [onePointProd]

theorem onePointProd_eq_infty {x : OnePoint ℝ × OnePoint ℝ} (h : onePointProd ℝ ℝ x = ∞) :
    x.1 = ∞ ∨ x.2 = ∞ := by
  obtain ⟨a, s⟩ := x
  induction a using OnePoint.rec <;> induction s using OnePoint.rec <;> simp_all [onePointProd]

theorem circleNeg_circleNeg (s : OnePoint ℝ) : circleNeg (circleNeg s) = s := by
  induction s using OnePoint.rec with
  | infty => rfl
  | coe s => exact congrArg OnePoint.some (neg_neg s)

theorem planeReflExt_zero (a s : OnePoint ℝ) :
    planeReflExt (0, onePointProd ℝ ℝ (a, s)) = onePointProd ℝ ℝ (a, circleNeg s) := by
  induction a using OnePoint.rec with
  | infty => rfl
  | coe a =>
    induction s using OnePoint.rec with
    | infty => rfl
    | coe s =>
      refine congrArg OnePoint.some ?_
      simp [planeRefl]

theorem planeReflExt_one (a s : OnePoint ℝ) :
    planeReflExt (1, onePointProd ℝ ℝ (a, s)) = onePointProd ℝ ℝ (s, a) := by
  induction a using OnePoint.rec with
  | infty => induction s using OnePoint.rec <;> rfl
  | coe a =>
    induction s using OnePoint.rec with
    | infty => rfl
    | coe s =>
      refine congrArg OnePoint.some ?_
      simp [planeRefl]

theorem onePointProd_surjective : Function.Surjective (onePointProd ℝ ℝ) := fun z => by
  induction z using OnePoint.rec with
  | infty => exact ⟨(∞, ∞), rfl⟩
  | coe p => exact ⟨(.some p.1, .some p.2), rfl⟩

theorem onePointProd_fibre {x y : OnePoint ℝ × OnePoint ℝ}
    (h : onePointProd ℝ ℝ x = onePointProd ℝ ℝ y) :
    x = y ∨ ((x.1 = ∞ ∨ x.2 = ∞) ∧ (y.1 = ∞ ∨ y.2 = ∞)) := by
  obtain ⟨a, s⟩ := x
  obtain ⟨a', s'⟩ := y
  induction a using OnePoint.rec <;> induction s using OnePoint.rec <;>
    induction a' using OnePoint.rec <;> induction s' using OnePoint.rec <;>
    simp_all [onePointProd]

/-- A map on `Z × (S¹ × S¹)` based in both circles descends to `Z × S²`. -/
def planeLift {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    (F : C(Z × (OnePoint ℝ × OnePoint ℝ), Y)) (b : Y)
    (h : ∀ z as, as.1 = ∞ ∨ as.2 = ∞ → F (z, as) = b) : C(Z × OnePoint (ℝ × ℝ), Y) :=
  IsQuotientMap.lift (f := (ContinuousMap.id Z).prodMap (onePointProd ℝ ℝ))
    ((isProperMap_id.prodMap (onePointProd ℝ ℝ).continuous.isProperMap).isClosedMap.isQuotientMap
      ((ContinuousMap.id Z).prodMap (onePointProd ℝ ℝ)).continuous
      (Function.surjective_id.prodMap onePointProd_surjective)) F (by
    rintro ⟨z, x⟩ ⟨z', y⟩ e
    obtain ⟨rfl, e'⟩ := Prod.ext_iff.1 e
    rcases onePointProd_fibre e' with rfl | ⟨hx, hy⟩
    · rfl
    · exact (h z x hx).trans (h z y hy).symm)

theorem planeLift_apply {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    (F : C(Z × (OnePoint ℝ × OnePoint ℝ), Y)) (b : Y)
    (h : ∀ z as, as.1 = ∞ ∨ as.2 = ∞ → F (z, as) = b) (z : Z) (as : OnePoint ℝ × OnePoint ℝ) :
    planeLift F b h (z, onePointProd ℝ ℝ as) = F (z, as) := by
  have key : ∀ (hq : IsQuotientMap ((ContinuousMap.id Z).prodMap (onePointProd ℝ ℝ))) hf,
      hq.lift F hf (z, onePointProd ℝ ℝ as) = F (z, as) := fun hq hf =>
    DFunLike.congr_fun (hq.lift_comp F hf) (z, as)
  exact key _ _

/-- The suspension map is surjective: a class is the suspension of the map obtained by reading
the last circle coordinate in a fixed line, the two orders of these coordinates being joined by
a path of plane reflections, applied before and after. -/
theorem suspensionMap_surjective (X : GPrespectrum.{w, u, v} 𝒰) (H : Subgroup G)
    (T : 𝒰.indexingSet) (n : ℕ) : Function.Surjective (suspensionMap X H T n) := by
  intro cg
  induction cg using Quot.ind with | mk k => ?_
  obtain ⟨W, k⟩ := k
  obtain ⟨W', L⟩ := someLine W
  let T' : 𝒰.indexingSet := indexSup T L.V
  let L₁ : LineData T T' :=
    ⟨L.V, rfl, Submodule.IsOrtho.mono_left k.le L.hTV, L.e, L.fix⟩
  have hW : W.1 ≤ W'.1 := L.hT ▸ le_sup_left
  have hV : L.V.1 ≤ W'.1 := L.hT ▸ le_sup_right
  have hT' : T'.1 ≤ W'.1 := sup_le (k.le.trans hW) hV
  let c : ↥(W'.1 ⊓ T'.1ᗮ) ≃ₜ ↥(W.1 ⊓ T.1ᗮ) := lineComplEquiv L k.le
  -- the representative, its last coordinate apart
  let g : C((OnePoint ↥(W'.1 ⊓ T'.1ᗮ) × (Fin n → OnePoint ℝ)) × OnePoint ℝ,
      X.suspension.space W) :=
    k.toFun.comp ⟨fun x => (c.onePointCongr x.1.1, Fin.snoc x.1.2 x.2),
      (c.onePointCongr.continuous.comp continuous_fst.fst).prodMk
        (Continuous.finSnoc continuous_fst.snd continuous_snd)⟩
  have hg : ∀ qy r, qy.1 = ∞ ∨ (∃ i, qy.2 i = ∞) ∨ r = ∞ →
      g (qy, r) = X.suspension.base W := by
    rintro ⟨q, y⟩ r (hq | ⟨i, hi⟩ | hr)
    · cases hq; exact k.map_infty _
    · exact k.map_base _ _
        ⟨i.castSucc, (Fin.snoc_castSucc (α := fun _ => OnePoint ℝ) r y i).trans hi⟩
    · exact k.map_base _ _ ⟨Fin.last n, (Fin.snoc_last (α := fun _ => OnePoint ℝ) r y).trans hr⟩
  have hga : ∀ a ∈ H, ∀ (p q : ↥(W'.1 ⊓ T'.1ᗮ)) y r, (q : U) = 𝒰.act a p →
      g ((.some q, y), r) = X.suspension.act W a (g ((.some p, y), r)) :=
    fun a ha p q y r hq => k.map_act a ha (c p) (c q) _ hq
  let c₀ : X.SRep H T' (n + 1) W' :=
    { le := hT'
      toFun := (deloop L).comp (g.comp ⟨fun x => ((x.1, Fin.tail x.2), x.2 0),
        (continuous_fst.prodMk (continuous_pi fun _ => (continuous_apply _).comp
          continuous_snd)).prodMk ((continuous_apply 0).comp continuous_snd)⟩)
      map_infty := fun y => by
        show deloop L (g ((∞, _), _)) = _
        rw [hg _ _ (.inl rfl), deloop_base]
      map_base := fun q y ⟨i, hi⟩ => by
        show deloop L (g ((q, _), _)) = _
        rw [hg _ _ ?_, deloop_base]
        induction i using Fin.cases with
        | zero => exact .inr (.inr hi)
        | succ j => exact .inr (.inl ⟨j, hi⟩)
      map_act := fun a ha p q y hq => by
        show deloop L (g ((.some q, Fin.tail y), y 0)) =
          X.act W' a (deloop L (g ((.some p, Fin.tail y), y 0)))
        rw [hga a ha p q _ _ hq, deloop_act] }
  refine ⟨(c₀.lineJoin L₁ (consFin n)).cls, ?_⟩
  show ((suspPair X).suspRep (Fin.last n) (c₀.lineJoin L₁ (consFin n))).cls = k.cls
  rw [← StableRep.cls_stab hW k]
  refine StableRep.Homot.cls_eq ?_
  -- `(x, (a, s)) ↦ σ(x, a) ∧ s` on the plane
  let Ψ₀ : C(X.space W × (OnePoint ℝ × OnePoint ℝ), X.suspension.space W') :=
    ⟨fun x => suspMk X W' (deloop L (suspMk X W (x.1, x.2.1)), x.2.2),
      (suspMk X W').continuous.comp (((deloop L).continuous.comp ((suspMk X W).continuous.comp
        (continuous_fst.prodMk continuous_snd.fst))).prodMk continuous_snd.snd)⟩
  have hΨ₀ : ∀ x as, x = X.base W ∨ as.1 = ∞ ∨ as.2 = ∞ →
      Ψ₀ (x, as) = X.suspension.base W' := by
    rintro x as (h | h | h)
    · exact suspMk_wedge
        (.inl ((congrArg (deloop L) (suspMk_wedge (.inl h))).trans (deloop_base L)))
    · exact suspMk_wedge
        (.inl ((congrArg (deloop L) (suspMk_wedge (.inr h))).trans (deloop_base L)))
    · exact suspMk_wedge (.inr h)
  let Ψ := planeLift Ψ₀ (X.suspension.base W') fun x as h => hΨ₀ x as (.inr h)
  let Λ₀ : C((I × OnePoint ℝ) × (X.space W × OnePoint ℝ), X.suspension.space W') :=
    Ψ.comp ⟨fun x => (x.2.1, planeReflExt (x.1.1, onePointProd ℝ ℝ (x.2.2, x.1.2))),
      continuous_snd.fst.prodMk (planeReflExt.continuous.comp (continuous_fst.fst.prodMk
        ((onePointProd ℝ ℝ).continuous.comp (continuous_snd.snd.prodMk continuous_fst.snd))))⟩
  have hΛ₀ : ∀ ts (q : X.space W × OnePoint ℝ), q.1 = X.base W ∨ q.2 = ∞ ∨ ts.2 = ∞ →
      Λ₀ (ts, q) = X.suspension.base W' := by
    rintro ⟨t, s⟩ ⟨x, b⟩ (h | h | h)
    all_goals show Ψ (x, planeReflExt (t, onePointProd ℝ ℝ (b, s))) = _
    · obtain ⟨as, e⟩ := onePointProd_surjective (planeReflExt (t, onePointProd ℝ ℝ (b, s)))
      rw [← e, planeLift_apply]
      exact hΨ₀ _ _ (.inl h)
    all_goals
      rw [onePointProd_wedge (x := (b, s)) (by first | exact .inl h | exact .inr h),
        planeReflExt_infty, ← onePointProd_wedge (x := (∞, ∞)) (.inl rfl), planeLift_apply]
      exact hΨ₀ _ _ (.inr (.inl rfl))
  let Λ : C((I × OnePoint ℝ) × X.suspension.space W, X.suspension.space W') :=
    { toFun := fun x => Quot.lift (fun q => Λ₀ (x.1, q))
        (fun q q' h => (hΛ₀ x.1 q (h.1.imp_right .inl)).trans
          (hΛ₀ x.1 q' (h.2.imp_right .inl)).symm) x.2
      continuous_toFun := (suspMk_isQuotientMap W).continuous_lift_prod_right Λ₀.continuous }
  let Γ₀ : C((I × (OnePoint ↥(W'.1 ⊓ T'.1ᗮ) × (Fin n → OnePoint ℝ))) × (OnePoint ℝ × OnePoint ℝ),
      X.suspension.space W') :=
    Λ.comp ⟨fun x => ((x.1.1, x.2.2), g (x.1.2, x.2.1)),
      (continuous_fst.fst.prodMk continuous_snd.snd).prodMk
        (g.continuous.comp (continuous_fst.snd.prodMk continuous_snd.fst))⟩
  have hΛb : ∀ ts, Λ (ts, X.suspension.base W) = X.suspension.base W' := fun ts =>
    hΛ₀ ts _ (.inl rfl)
  have hΓ₀ : ∀ z as, z.2.1 = ∞ ∨ (∃ i, z.2.2 i = ∞) ∨ as.1 = ∞ ∨ as.2 = ∞ →
      Γ₀ (z, as) = X.suspension.base W' := by
    rintro ⟨t, qy⟩ ⟨a, s⟩ h
    show Λ ((t, s), g (qy, a)) = _
    rcases h with h | h | h | h
    · rw [hg _ _ (.inl h), hΛb]
    · rw [hg _ _ (.inr (.inl h)), hΛb]
    · rw [hg _ _ (.inr (.inr h)), hΛb]
    · generalize g (qy, a) = z
      induction z using Quot.ind with
      | mk z => exact hΛ₀ _ _ (.inr (.inr h))
  let Γ := planeLift Γ₀ (X.suspension.base W') fun z as h => hΓ₀ z as (.inr (.inr h))
  let g₁ : C(OnePoint ↥(W'.1 ⊓ T'.1ᗮ) × (I × (Fin (n + 1) → OnePoint ℝ)) × OnePoint ↥L.V.1,
      X.suspension.space W') :=
    Γ.comp ⟨fun x => ((x.2.1.1, (x.1, Fin.init x.2.1.2)), planeReflExt (x.2.1.1,
        onePointProd ℝ ℝ (L.e.onePointCongr x.2.2, x.2.1.2 (Fin.last n)))),
      (continuous_snd.fst.fst.prodMk (continuous_fst.prodMk (continuous_pi fun i =>
        (continuous_apply i.castSucc).comp continuous_snd.fst.snd))).prodMk
        (planeReflExt.continuous.comp (continuous_snd.fst.fst.prodMk
          ((onePointProd ℝ ℝ).continuous.comp ((L.e.onePointCongr.continuous.comp
            continuous_snd.snd).prodMk ((continuous_apply (Fin.last n)).comp
              continuous_snd.fst.snd)))))⟩
  have hg₁ : ∀ q t y v, q = ∞ ∨ v = ∞ ∨ (∃ i, y i = ∞) →
      g₁ (q, (t, y), v) = X.suspension.base W' := by
    intro q t y v h
    show Γ ((t, (q, Fin.init y)), planeReflExt (t, onePointProd ℝ ℝ (L.e.onePointCongr v,
      y (Fin.last n)))) = _
    obtain ⟨as, e⟩ := onePointProd_surjective (planeReflExt (t, onePointProd ℝ ℝ
      (L.e.onePointCongr v, y (Fin.last n))))
    rw [← e, planeLift_apply]
    rcases h with h | h | ⟨i, h⟩
    · exact hΓ₀ _ _ (.inl h)
    · refine hΓ₀ _ _ (.inr (.inr (onePointProd_eq_infty ?_)))
      rw [e, h, onePointProd_wedge (.inl rfl), planeReflExt_infty]
    · induction i using Fin.lastCases with
      | last =>
        refine hΓ₀ _ _ (.inr (.inr (onePointProd_eq_infty ?_)))
        rw [e, h, onePointProd_wedge (.inr rfl), planeReflExt_infty]
      | cast j => exact hΓ₀ _ _ (.inr (.inl ⟨j, h⟩))
  refine ⟨(onePointSplitExt (psiSplit L₁.hT L₁.hTV hT')
      (Function.LeftInverse.isClosedEmbedding (psiJoin_split L₁.hT L₁.hTV hT')
        (psiJoin L₁.hT L₁.hTV hT').continuous (psiSplit L₁.hT L₁.hTV hT').continuous)
      (X.suspension.base W') g₁ (fun _ _ => hg₁ _ _ _ _ (.inl rfl))
      (fun _ _ => hg₁ _ _ _ _ (.inr (.inl rfl)))).comp ⟨fun x => (x.2.1, (x.1, x.2.2)),
        by fun_prop⟩, ?_, ?_, fun t y => rfl, ?_, ?_⟩
  · rintro ⟨p, y⟩
    induction p using OnePoint.rec with
    | infty =>
      refine Eq.trans ?_ (StableRep.map_infty _ y).symm
      rfl
    | coe p =>
      show g₁ (.some (psiSplit L₁.hT L₁.hTV hT' p).1, (0, y),
          .some (psiSplit L₁.hT L₁.hTV hT' p).2) =
        suspMk X W' ((c₀.lineJoin L₁ (consFin n)).toFun
          (.some p, Fin.removeNth (Fin.last n) y), y (Fin.last n))
      generalize hx : psiSplit L₁.hT L₁.hTV hT' p = x
      show Γ ((0, (.some x.1, Fin.init y)), planeReflExt (0, onePointProd ℝ ℝ
          (L.e.onePointCongr (.some x.2), y (Fin.last n)))) =
        suspMk X W' (c₀.toFun (.some (psiSplit L₁.hT L₁.hTV hT' p).1,
          Fin.cons (L.e.onePointCongr (.some (psiSplit L₁.hT L₁.hTV hT' p).2))
            (Fin.removeNth (Fin.last n) y)), y (Fin.last n))
      rw [hx, Fin.removeNth_last]
      generalize L.e.onePointCongr (OnePoint.some x.2) = a, y (Fin.last n) = s, Fin.init y = z
      rw [planeReflExt_zero, planeLift_apply]
      show Λ ((0, circleNeg s), g ((.some x.1, z), a)) =
        suspMk X W' (deloop L (g ((.some x.1, Fin.tail (Fin.cons a z : Fin (n + 1) → OnePoint ℝ)),
          (Fin.cons a z : Fin (n + 1) → OnePoint ℝ) 0)), s)
      rw [Fin.tail_cons, Fin.cons_zero]
      generalize g ((OnePoint.some x.1, z), a) = w
      induction w using Quot.ind with
      | mk w =>
        show Ψ (w.1, planeReflExt (0, onePointProd ℝ ℝ (w.2, circleNeg s))) = _
        rw [planeReflExt_zero, circleNeg_circleNeg, planeLift_apply]
        rfl
  · intro p y
    show g₁ (.some (psiSplit L₁.hT L₁.hTV hT' p).1, (1, y),
        .some (psiSplit L₁.hT L₁.hTV hT' p).2) = (k.stab hW).toFun (.some p, y)
    generalize hx : psiSplit L₁.hT L₁.hTV hT' p = x
    have hp : (p : U) = x.1 + x.2 := by
      rw [← hx]; exact (congrArg Subtype.val (psiJoin_split L₁.hT L₁.hTV hT' p)).symm
    rw [StableRep.stab_apply hW k p (c x.1) (psiJoin L.hT L.hTV le_rfl (0, x.2))
      (by show (p : U) = (x.1 : U) + ((0 : U) + (x.2 : U)); rw [zero_add, hp])]
    show Γ ((1, (.some x.1, Fin.init y)), planeReflExt (1, onePointProd ℝ ℝ
      (L.e.onePointCongr (.some x.2), y (Fin.last n)))) = _
    rw [planeReflExt_one, planeLift_apply]
    show Λ ((1, L.e.onePointCongr (.some x.2)), g ((.some x.1, Fin.init y), y (Fin.last n))) =
      X.suspension.structureMap W W' hW (k.toFun (.some (c x.1), y),
        .some (psiJoin L.hT L.hTV le_rfl (0, x.2)))
    rw [show g ((OnePoint.some x.1, Fin.init y), y (Fin.last n)) =
      k.toFun (.some (c x.1), y) from
        congrArg (fun z => k.toFun (.some (c x.1), z)) (Fin.snoc_init_self y)]
    generalize k.toFun (OnePoint.some (c x.1), y) = w
    induction w using Quot.ind with
    | mk w =>
      show Ψ (w.1, planeReflExt (1, onePointProd ℝ ℝ (w.2, L.e.onePointCongr (.some x.2)))) = _
      rw [planeReflExt_one, planeLift_apply]
      show suspMk X W' (X.structureMap W W' hW (w.1,
          .some (psiJoin L.hT L.hTV le_rfl (0, L.e.symm (L.e x.2)))), w.2) = _
      rw [L.e.symm_apply_apply]
      rfl
  · intro t p y hy
    induction p using OnePoint.rec with
    | infty => rfl
    | coe p => exact hg₁ _ _ _ _ (.inr (.inr hy))
  · intro t a ha p q y hq
    obtain ⟨h₁, h₂⟩ := psiSplit_act L₁.hT L₁.hTV hT' a p q hq
    have e₂ : (psiSplit L₁.hT L₁.hTV hT' q).2 = (psiSplit L₁.hT L₁.hTV hT' p).2 :=
      Subtype.ext (h₂.trans (L.fix a _ (psiSplit L₁.hT L₁.hTV hT' p).2.2))
    show g₁ (.some (psiSplit L₁.hT L₁.hTV hT' q).1, (t, y),
        .some (psiSplit L₁.hT L₁.hTV hT' q).2) = X.suspension.act W' a
      (g₁ (.some (psiSplit L₁.hT L₁.hTV hT' p).1, (t, y),
        .some (psiSplit L₁.hT L₁.hTV hT' p).2))
    rw [e₂]
    generalize (psiSplit L₁.hT L₁.hTV hT' q).1 = q', psiSplit L₁.hT L₁.hTV hT' p = x at h₁ ⊢
    show Γ ((t, (.some q', Fin.init y)), planeReflExt (t, onePointProd ℝ ℝ
        (L.e.onePointCongr (.some x.2), y (Fin.last n)))) = X.suspension.act W' a
      (Γ ((t, (.some x.1, Fin.init y)), planeReflExt (t, onePointProd ℝ ℝ
        (L.e.onePointCongr (.some x.2), y (Fin.last n)))))
    obtain ⟨as, e⟩ := onePointProd_surjective (planeReflExt (t, onePointProd ℝ ℝ
      (L.e.onePointCongr (OnePoint.some x.2), y (Fin.last n))))
    rw [← e, planeLift_apply, planeLift_apply]
    show Λ ((t, as.2), g ((.some q', _), as.1)) =
      X.suspension.act W' a (Λ ((t, as.2), g ((.some x.1, _), as.1)))
    rw [hga a ha x.1 q' _ _ h₁]
    generalize g ((OnePoint.some x.1, Fin.init y), as.1) = w
    induction w using Quot.ind with
    | mk w =>
      show Ψ (X.act W a w.1, planeReflExt (t, onePointProd ℝ ℝ (w.2, as.2))) =
        X.suspension.act W' a (Ψ (w.1, planeReflExt (t, onePointProd ℝ ℝ (w.2, as.2))))
      obtain ⟨bs, e'⟩ := onePointProd_surjective (planeReflExt (t, onePointProd ℝ ℝ (w.2, as.2)))
      rw [← e', planeLift_apply, planeLift_apply]
      exact congrArg (fun x => suspMk X W' (x, bs.2)) (deloop_act L a (suspMk X W (w.1, bs.1)))

/-- The suspension map is a bijection: the suspension isomorphism. -/
theorem suspensionMap_bijective (X : GPrespectrum.{w, u, v} 𝒰) (H : Subgroup G)
    (T : 𝒰.indexingSet) (n : ℕ) : Function.Bijective (suspensionMap X H T n) :=
  ⟨suspensionMap_injective X H T n, suspensionMap_surjective X H T n⟩

variable (X) in
/-- The quotient `X ∧ S¹` is a smash product, for every prespectrum. -/
theorem suspPair_isSmash : (suspPair X).IsSmash := fun W =>
  ⟨suspMk_isQuotientMap W, suspMk_eq_iff W⟩

/-- Any pairing exhibiting a smash product with `S¹` is the suspension, level by level. -/
theorem Pairing.IsSmash.exists_suspension_homeomorph {Z : GPrespectrum.{w, u, v} 𝒰}
    {P : X.Pairing Z (∞ : OnePoint ℝ) fun _ s => s} (hP : P.IsSmash) (W : 𝒰.indexingSet) :
    ∃ e : X.suspension.space W ≃ₜ Z.space W, ∀ x s, e (suspMk X W (x, s)) = P.map W (x, s) := by
  have hf : ∀ p q, suspMk X W p = suspMk X W q ↔ P.map W p = P.map W q := fun p q =>
    (suspMk_eq_iff W p q).trans ((hP W).2 p q).symm
  let φ : X.suspension.space W → Z.space W :=
    Quot.lift (P.map W) fun p q h => ((hP W).2 p q).2 (.inr h)
  have hφ : Continuous φ := (suspMk_isQuotientMap W).continuous_iff.2 (P.map W).continuous
  have hinj : Function.Injective φ := fun a b => by
    induction a using Quot.ind with | mk p => ?_
    induction b using Quot.ind with | mk q => ?_
    exact (hf p q).2
  have hq : IsQuotientMap φ :=
    IsQuotientMap.of_comp (suspMk X W).continuous hφ (hP W).1
  let E := Equiv.ofBijective φ ⟨hinj, hq.surjective⟩
  have hE : Continuous E.symm := hq.continuous_iff.2 <| by
    rw [show (E.symm ∘ φ) = id from funext E.symm_apply_apply]
    exact continuous_id
  exact ⟨{ toEquiv := E, continuous_toFun := hφ, continuous_invFun := hE }, fun _ _ => rfl⟩

variable (X) in
/-- The counit `ΩX ∧ S¹ → X`, `ω ∧ s ↦ ω(s)`. -/
def suspensionCounit : X.loop.suspension ⟶ X where
  toHom :=
    { map := fun W => ⟨Quot.lift ((loopEval X).map W) fun p q h => by
          have hb : ∀ p : X.loop.space W × OnePoint ℝ, p.1 = X.loop.base W ∨ p.2 = ∞ →
              (loopEval X).map W p = X.base W := by
            rintro ⟨ω, s⟩ (e | e)
            · cases e; exact (loopEval X).map_base W s
            · cases e; exact (loopEval X).map_infty W ω
          exact (hb p h.1).trans (hb q h.2).symm,
        (suspMk_isQuotientMap (X := X.loop) W).continuous_iff.2 ((loopEval X).map W).continuous⟩
      map_base := fun _ => rfl
      map_structureMap := fun V W h p => by
        obtain ⟨z, r⟩ := p
        induction z using Quot.ind with
        | mk q => exact (loopEval X).map_structureMap V W h q.1 r q.2 }
  map_act W g z := by
    induction z using Quot.ind with
    | mk q => exact (loopEval X).map_act W g q.1 q.2

/-- The counit carries the suspension to the loop isomorphism. -/
theorem suspensionCounit_suspensionMap (c : X.loop.homotopyGroup H T n) :
    StableClasses.map (suspensionCounit X) (suspensionMap X.loop H T n c) = loopMap X H T n c := by
  induction c using Quot.ind with
  | mk f => exact congrArg (Quot.mk _) (Sigma.ext rfl (heq_of_eq (StableRep.ext
      (ContinuousMap.ext fun _ => rfl))))

end SuspensionInjective

end CoordinateFree.GPrespectrum

namespace OrthogonalSpectrum

/-- `λ^0_X` is the identity `X_n ∧ S⁰ = X_n` (the unit of the λ-maps).
See more: Schwede, Global homotopy theory, (3.1.23).
Catalogue: ht-con-comparison-morphism-v-x-x-s-v-sh-v-x. -/
theorem lambda_zero (X : OrthogonalSpectrum.{u}) (n : ℕ) (x : X.X n) :
    X.lambda n 0 n rfl (x, ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) = x :=
  X.σ_zero n x

/-- Transitivity: `λ^W_{sh_V X} ∘ (λ^V_X ∧ S^W) = λ^{V ⊕ W}_X`, `S^V ∧ S^W = S^{V ⊕ W}` by
`(a, b) ↦ (a, b)`.
See more: Schwede, Global homotopy theory, (3.1.23).
Catalogue: ht-con-comparison-morphism-v-x-x-s-v-sh-v-x. -/
theorem lambda_trans (X : OrthogonalSpectrum.{u}) (n m p l : ℕ) (h : n + m + p = l) (x : X.X n)
    (a : Fin m → ℝ) (b : Fin p → ℝ) :
    X.lambda (n + m) p l h (X.lambda n m (n + m) rfl (x, (a : OnePoint (Fin m → ℝ))),
        (b : OnePoint (Fin p → ℝ))) =
      X.lambda n (m + p) l (by omega) (x, ((Fin.append a b : Fin (m + p) → ℝ) :
        OnePoint (Fin (m + p) → ℝ))) :=
  X.σ_assoc n m p (n + m) l rfl h x a b

/-- `τ_{k,V}` puts coordinate `n + k + j` of `ℝⁿ ⊕ ℝᵏ ⊕ V` at place `n + j` (`j < m`) of
`ℝⁿ ⊕ V ⊕ ℝᵏ`.
See more: Schwede, Global homotopy theory, (3.1.26).
Catalogue: ht-con-shift-commutation-isomorphism-k-v-sh-k-sh-v-x-sh-v-sh-k-x. -/
theorem twistPerm_natAdd_castAdd (n k m : ℕ) (j : Fin m) :
    twistPerm n k m (finCongr (by omega) (Fin.natAdd n (Fin.castAdd k j))) =
      Fin.natAdd n (Fin.natAdd k j) := by
  simp only [twistPerm, finCongr_symm, finCongr_apply, Equiv.trans_apply, Fin.cast_cast,
    Fin.cast_eq_self, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Equiv.coe_refl,
    Sum.map_inr, finAddFlip_apply_castAdd, finSumFinEquiv_apply_right]

/-- `τ_{k,V}` puts coordinate `n + j` of `ℝⁿ ⊕ ℝᵏ ⊕ V` at place `n + m + j` (`j < k`) of
`ℝⁿ ⊕ V ⊕ ℝᵏ`.
See more: Schwede, Global homotopy theory, (3.1.26).
Catalogue: ht-con-shift-commutation-isomorphism-k-v-sh-k-sh-v-x-sh-v-sh-k-x. -/
theorem twistPerm_natAdd_natAdd (n k m : ℕ) (j : Fin k) :
    twistPerm n k m (finCongr (by omega) (Fin.natAdd n (Fin.natAdd m j))) =
      Fin.natAdd n (Fin.castAdd m j) := by
  simp only [twistPerm, finCongr_symm, finCongr_apply, Equiv.trans_apply, Fin.cast_cast,
    Fin.cast_eq_self, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Equiv.coe_refl,
    Sum.map_inr, finAddFlip_apply_natAdd, finSumFinEquiv_apply_right]

/-- Each level `τ_{k,V}(ℝⁿ)` is a bijection, with inverse `X(ℝⁿ ⊕ τ_{ℝᵏ,V}⁻¹)`.
See more: Schwede, Global homotopy theory, (3.1.26).
Catalogue: ht-con-shift-commutation-isomorphism-k-v-sh-k-sh-v-x-sh-v-sh-k-x. -/
theorem twist_bijective (X : OrthogonalSpectrum.{u}) (n k m : ℕ) :
    Function.Bijective (X.twist n k m) := by
  have h₁ : permOrth (twistPerm n k m)⁻¹ * permOrth (twistPerm n k m) = 1 :=
    Subtype.ext (by simp only [permOrth, Submonoid.mk_mul_mk, ← Matrix.permMatrix_mul,
      mul_inv_cancel, Matrix.permMatrix_one, OneMemClass.coe_one])
  have h₂ : permOrth (twistPerm n k m) * permOrth (twistPerm n k m)⁻¹ = 1 :=
    Subtype.ext (by simp only [permOrth, Submonoid.mk_mul_mk, ← Matrix.permMatrix_mul,
      inv_mul_cancel, Matrix.permMatrix_one, OneMemClass.coe_one])
  refine ⟨fun x y hxy => ?_, fun y => ⟨X.act _ (permOrth (twistPerm n k m)⁻¹) y, ?_⟩⟩
  · have := congrArg (X.act _ (permOrth (twistPerm n k m)⁻¹)) hxy
    simpa only [twist, ← X.act_mul, h₁, X.act_one] using this
  · simp only [twist, ← X.act_mul, h₂, X.act_one]

/-- Degenerate case `k = 0`: `τ_{0,V}` is the identity of `X_{n+(0+m)}`.
See more: Schwede, Global homotopy theory, (3.1.26).
Catalogue: ht-con-shift-commutation-isomorphism-k-v-sh-k-sh-v-x-sh-v-sh-k-x. -/
theorem twist_zero (X : OrthogonalSpectrum.{u}) (n m : ℕ) : X.twist n 0 m = id := by
  have hπ : twistPerm n 0 m = 1 := by
    ext i : 1
    induction i using Fin.addCases with
    | left j =>
      simp only [twistPerm, Nat.add_zero, finCongr_symm, Equiv.trans_apply, finCongr_apply,
        Fin.cast_castAdd_right, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
        Equiv.coe_refl, Sum.map_inl, id_eq, finSumFinEquiv_apply_left, Equiv.Perm.coe_one]
    | right j =>
      induction j using Fin.addCases with
      | left j => exact j.elim0
      | right j =>
        have e := twistPerm_natAdd_castAdd n 0 m j
        rwa [show finCongr (by omega) (Fin.natAdd n (Fin.castAdd 0 j)) =
          Fin.natAdd n (Fin.natAdd 0 j) from Fin.ext (by
            simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd,
              Nat.zero_add])] at e
  have h1 : permOrth (1 : Equiv.Perm (Fin (n + (0 + m)))) = 1 :=
    Subtype.ext (by simp only [permOrth, Matrix.permMatrix_one, OneMemClass.coe_one])
  funext x
  rw [twist, hπ, h1, X.act_one]; rfl

end OrthogonalSpectrum

universe w₁ u₁

open CategoryTheory OnePoint Topology unitInterval CoordinateFree CoordinateFree.GPrespectrum

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.HomotopyGroups

section Smash

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

end Smash

section Sphere

variable {G : Type w₁} [Group G] [TopologicalSpace G]
  {U : Type u₁} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- `(x, t, a) ↦ (x + a, t)`, `V × ℝ × (W - V) → W × ℝ`. -/
def suspSumMap (V W : Submodule ℝ U) (h : V ≤ W) : (↥V × ℝ) × ↥(W ⊓ Vᗮ) → ↥W × ℝ :=
  fun p => (sumMap V W h (p.1.1, p.2), p.1.2)

/-- `suspSumMap` is continuous. -/
theorem continuous_suspSumMap (V W : Submodule ℝ U) (h : V ≤ W) :
    Continuous (suspSumMap V W h) :=
  ((continuous_sumMap V W h).comp ((continuous_fst.comp continuous_fst).prodMk
    continuous_snd)).prodMk (continuous_snd.comp continuous_fst)

/-- Preimages under `suspSumMap` of compacta lie in products of closed compacta. -/
theorem suspSumMap_proper (V W : Submodule ℝ U) [FiniteDimensional ℝ W] (h : V ≤ W)
    (K : Set (↥W × ℝ)) (hKk : IsCompact K) : ∃ K₁ : Set (↥V × ℝ), ∃ K₂ : Set ↥(W ⊓ Vᗮ),
      IsClosed K₁ ∧ IsCompact K₁ ∧ IsClosed K₂ ∧ IsCompact K₂ ∧
        suspSumMap V W h ⁻¹' K ⊆ K₁ ×ˢ K₂ := by
  obtain ⟨K₁, K₂, h1c, h1k, h2c, h2k, hsub⟩ :=
    sumMap_proper V W h (Prod.fst '' K) (hKk.image continuous_fst)
  have hs : IsCompact (Prod.snd '' K) := hKk.image continuous_snd
  refine ⟨K₁ ×ˢ (Prod.snd '' K), K₂, h1c.prod hs.isClosed, h1k.prod hs, h2c, h2k, ?_⟩
  rintro ⟨⟨x, t⟩, a⟩ hK
  have h1 := hsub (show sumMap V W h (x, a) ∈ Prod.fst '' K from ⟨_, hK, rfl⟩)
  exact ⟨⟨h1.1, _, hK, rfl⟩, h1.2⟩

/-- `S^V ∧ S¹ ∧ S^{W-V} → S^W ∧ S¹`, `(x, t, a) ↦ (x + a, t)`. -/
def suspStructureMap (V W : Submodule ℝ U) [FiniteDimensional ℝ W] (h : V ≤ W) :
    C(OnePoint (↥V × ℝ) × OnePoint ↥(W ⊓ Vᗮ), OnePoint (↥W × ℝ)) :=
  ⟨smashExt (suspSumMap V W h), continuous_smashExt (continuous_suspSumMap V W h)
    fun K _ hK => suspSumMap_proper V W h K hK⟩

variable (𝒰 : GUniverse G U)

variable [DiscreteTopology G]

/-- The suspension `ΣS` of the sphere `G`-prespectrum, `(ΣS)_V = S^V ∧ S¹ = S^{V × ℝ}`, `G`
acting on `V` and trivially on `ℝ`, `i_{V,W}((x, t), a) = (x + a, t)`. -/
def suspSphere : GPrespectrum.{w₁, u₁, u₁} 𝒰 where
  space V := OnePoint (↥V.1 × ℝ)
  base _ := ∞
  structureMap V W h :=
    have := W.2.1
    suspStructureMap V.1 W.1 h
  structureMap_base _ _ _ _ := rfl
  structureMap_infty _ _ _ x := by induction x using OnePoint.rec <;> rfl
  structureMap_self V x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe y => exact congrArg OnePoint.some (Prod.ext (Subtype.ext (add_zero (y.1 : U))) rfl)
  structureMap_trans _ _ _ _ _ x a b := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe y => exact congrArg OnePoint.some (Prod.ext (Subtype.ext (add_assoc (y.1 : U) a b)) rfl)
  act V g := ((actHomeo 𝒰 V g).prodCongr (Homeomorph.refl ℝ)).onePointCongr
  continuous_act V := continuous_prod_of_discrete_left.2 fun g =>
    ((actHomeo 𝒰 V g).prodCongr (Homeomorph.refl ℝ)).onePointCongr.continuous
  act_one V x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe y =>
      exact congrArg OnePoint.some (Prod.ext (Subtype.ext (show 𝒰.act 1 y.1 = y.1 by
        simp only [map_one, LinearIsometryEquiv.coe_one, id_eq])) rfl)
  act_mul V g h x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe y =>
      refine congrArg OnePoint.some (Prod.ext (Subtype.ext ?_) rfl)
      show 𝒰.act (g * h) y.1 = 𝒰.act g (𝒰.act h y.1)
      rw [map_mul]; rfl
  act_base _ _ := rfl
  structureMap_act V W h g x a b hb := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe y =>
      refine congrArg OnePoint.some (Prod.ext (Subtype.ext ?_) rfl)
      change 𝒰.act g y.1 + b = 𝒰.act g (y.1 + a)
      rw [map_add, hb]

/-- The smash map `S^V × S¹ → S^V ∧ S¹ = S^{V × ℝ}`, collapsing the wedge. -/
def smashCircle (V : Submodule ℝ U) : C(OnePoint ↥V × OnePoint ℝ, OnePoint (↥V × ℝ)) :=
  ⟨smashExt id, continuous_smashExt continuous_id fun K _ hKk =>
    ⟨Prod.fst '' K, Prod.snd '' K, (hKk.image continuous_fst).isClosed,
      hKk.image continuous_fst, (hKk.image continuous_snd).isClosed, hKk.image continuous_snd,
      fun p hp => ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩⟩⟩

/-- The canonical pairing `S ∧ S¹ → ΣS` of the sphere `G`-prespectrum with the circle (trivial
action), levelwise the identification `S^V ∧ S¹ = S^{V × ℝ}`. -/
def suspPairing : (sphereGPrespectrum 𝒰).Pairing (suspSphere 𝒰) (∞ : OnePoint ℝ)
    fun _ s => s where
  map V := smashCircle V.1
  map_base _ _ := rfl
  map_infty _ x := by induction x using OnePoint.rec <;> rfl
  map_act V g x s := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe y => induction s using OnePoint.rec <;> rfl
  map_structureMap V W h x r s := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe y =>
      induction r using OnePoint.rec with
      | infty => induction s using OnePoint.rec <;> rfl
      | coe a => induction s using OnePoint.rec <;> rfl

/-- `S ∧ S¹ → ΣS` exhibits `ΣS = S ∧ S¹`: each level is a quotient map identifying exactly the
wedge `S^V ∨ S¹`. -/
theorem suspPairing_isSmash : (suspPairing 𝒰).IsSmash := by
  intro V
  have := V.2.1
  refine ⟨IsClosedMap.isQuotientMap (smashCircle V.1).continuous.isClosedMap
    (smashCircle V.1).continuous fun z => ?_, ?_⟩
  · induction z using OnePoint.rec with
    | infty => exact ⟨(∞, ∞), rfl⟩
    | coe z => exact ⟨(.some z.1, .some z.2), rfl⟩
  · rintro ⟨a, s⟩ ⟨b, t⟩
    revert a b
    change ∀ a b : OnePoint ↥V.1, smashExt id (a, s) = smashExt id (b, t) ↔
      (a, s) = (b, t) ∨ ((a = ∞ ∨ s = ∞) ∧ (b = ∞ ∨ t = ∞))
    intro a b
    induction a using OnePoint.rec <;> induction s using OnePoint.rec <;>
      induction b using OnePoint.rec <;> induction t using OnePoint.rec <;>
      simp only [smashExt_infty_left, smashExt_infty_right, smashExt_coe, id_eq, Prod.ext_iff,
        infty_ne_coe, coe_ne_infty, some_eq_iff, or_self, and_self, and_false, or_false, or_true,
        and_true, true_and, false_and]

/-- On the sphere `G`-prespectrum the concrete evaluation `ΩS ∧ S¹ → S` is not its reflection
`(f, s) ↦ f(-s)`: at the level `T = ℝ u` of a fixed unit vector, the loop `s ↦ s u` takes the
value `u` at `1` and `-u` at `-1`. So `loopMap` is built on the evaluation, not on the
reflected pairing that `Pairing.IsLoop` admits.
See more: Schwede, Global homotopy theory, equation (3.1.28), unnumbered definition preceding
Proposition 3.1.30.
Catalogue: ht-def-loop-isomorphism. -/
theorem loopEval_ne_loopEvalNeg :
    loopEval (sphereGPrespectrum 𝒰) ≠ loopEvalNeg (sphereGPrespectrum 𝒰) := by
  obtain ⟨u, hu0, hu⟩ := 𝒰.exists_fixed
  intro h
  let T := lineIndex 𝒰 u fun g => ⟨1, by rw [hu, one_smul]⟩
  let ℓ : ContinuousMap.BasedMap (∞ : OnePoint ℝ) ((sphereGPrespectrum 𝒰).base T) :=
    ⟨⟨fun s => lineSphere hu0 s, (lineSphere hu0).continuous⟩, rfl⟩
  have h1 := congrArg (fun P : (sphereGPrespectrum 𝒰).loop.Pairing (sphereGPrespectrum 𝒰)
    (∞ : OnePoint ℝ) (fun _ s => s) => P.map T (ℓ, ((1 : ℝ) : OnePoint ℝ))) h
  have h2 : lineSphere hu0 ((1 : ℝ) : OnePoint ℝ) = lineSphere hu0 ((-1 : ℝ) : OnePoint ℝ) := h1
  have h3 : (1 : ℝ) = -1 := OnePoint.coe_injective ((lineSphere hu0).injective h2)
  norm_num at h3

end Sphere

section Sign

variable {U : Type u₁} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

variable {P : Type u₁} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

variable [IsUniverse P]

end Sign

section Models

/-- A closed inhabitant of `Pairing.IsLoop`: the evaluation `ΩS ∧ S¹ → S` of the sphere
`ℤˣ`-prespectrum on `ℝ^∞ ⊕ (ℝ^∞)^σ` exhibits `ΩS = map_*(S¹, S)`.
See more: Schwede, Global homotopy theory, p. 238, prose (Construction 3.1.19).
Catalogue: ht-def-loop-isomorphism. -/
theorem signSphere_loopEval_isLoop : (loopEval signSphere).IsLoop :=
  loopEval_isLoop signSphere

/-- On the closed model `signSphere` the evaluation of `ΩS` is not its reflection `(f, s) ↦ f(-s)`,
though both pass `Pairing.IsLoop`.
See more: Schwede, Global homotopy theory, equation (3.1.28), unnumbered definition preceding
Proposition 3.1.30.
Catalogue: ht-def-loop-isomorphism. -/
theorem signSphere_loopEval_ne_loopEvalNeg :
    loopEval signSphere ≠ loopEvalNeg signSphere ∧ (loopEvalNeg signSphere).IsLoop :=
  ⟨loopEval_ne_loopEvalNeg signRealUniverse, loopEvalNeg_isLoop signSphere⟩

/-- Non-example: the pairing `S ∧ S¹ → S` that is constant at the base point does not exhibit
the sphere `ℤˣ`-prespectrum as its loop prespectrum, since `S^T` is more than a point for a line
`T`.
See more: Schwede, Global homotopy theory, equation (3.1.28), unnumbered definition preceding
Proposition 3.1.30.
Catalogue: ht-def-loop-isomorphism. -/
theorem exists_constant_pairing_not_isLoop :
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℝ U) (𝒰 : GUniverse ℤˣ U)
      (X : GPrespectrum.{0, 0, 0} 𝒰) (P : X.Pairing X (∞ : OnePoint ℝ) fun _ s => s),
      (∀ W x s, P.map W (x, s) = X.base W) ∧ ¬ P.IsLoop := by
  let P : signSphere.Pairing signSphere (∞ : OnePoint ℝ) fun _ s => s :=
    { map := fun W => .const _ (signSphere.base W)
      map_base := fun _ _ => rfl
      map_infty := fun _ _ => rfl
      map_act := fun W g _ _ => (signSphere.act_base W g).symm
      map_structureMap := fun V W h _ r _ => (signSphere.structureMap_base V W h r).symm }
  refine ⟨_, _, _, _, _, P, fun _ _ _ => rfl, fun hP => ?_⟩
  obtain ⟨u, hu0, hu⟩ := signRealUniverse.exists_fixed
  let T := lineIndex signRealUniverse u fun g => ⟨1, by rw [hu, one_smul]⟩
  exact OnePoint.coe_ne_infty _ (hP.ext (W := T)
    (y := (OnePoint.some ⟨u, Submodule.mem_span_singleton_self u⟩ : OnePoint ↥T.1))
    (y' := (∞ : OnePoint ↥T.1)) fun _ => rfl)

/-- Non-example: the pairing `S ∧ S¹ → *` to a point is a quotient map at every level but is no
smash product, since it identifies finite points.
See more: Schwede, Global homotopy theory, equation (3.1.29), unnumbered definition preceding
Proposition 3.1.30.
Catalogue: ht-def-suspension-isomorphism. -/
theorem exists_quotient_pairing_not_isSmash :
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℝ U) (𝒰 : GUniverse ℤˣ U)
      (X Z : GPrespectrum.{0, 0, 0} 𝒰) (P : X.Pairing Z (∞ : OnePoint ℝ) fun _ s => s),
      (∀ W, IsQuotientMap (P.map W)) ∧ ¬ P.IsSmash := by
  let Z : GPrespectrum.{0, 0, 0} signRealUniverse :=
    { space := fun _ => PUnit
      base := fun _ => PUnit.unit
      structureMap := fun _ _ _ => ContinuousMap.const _ PUnit.unit
      structureMap_base := fun _ _ _ _ => rfl
      structureMap_infty := fun _ _ _ _ => rfl
      structureMap_self := fun _ _ => rfl
      structureMap_trans := fun _ _ _ _ _ _ _ _ => rfl
      act := fun _ _ x => x
      continuous_act := fun _ => continuous_snd
      act_one := fun _ _ => rfl
      act_mul := fun _ _ _ _ => rfl
      act_base := fun _ _ => rfl
      structureMap_act := fun _ _ _ _ _ _ _ _ => rfl }
  let P : signSphere.Pairing Z (∞ : OnePoint ℝ) fun _ s => s :=
    { map := fun W => .const _ PUnit.unit
      map_base := fun _ _ => rfl
      map_infty := fun _ _ => rfl
      map_act := fun _ _ _ _ => rfl
      map_structureMap := fun _ _ _ _ _ _ => rfl }
  refine ⟨_, _, _, _, _, _, P, fun W => ?_, fun hP => ?_⟩
  · have := (show IsOpenMap (P.map W) from fun _ _ => isOpen_discrete (α := PUnit) _).isQuotientMap (P.map W).continuous
      (fun _ => ⟨(signSphere.base W, (∞ : OnePoint ℝ)), rfl⟩)
    exact this
  · obtain ⟨u, hu0, hu⟩ := signRealUniverse.exists_fixed
    let T := lineIndex signRealUniverse u fun g => ⟨1, by rw [hu, one_smul]⟩
    rcases ((hP T).2 ((∞ : OnePoint ↥T.1), ∞)
      ((OnePoint.some ⟨u, Submodule.mem_span_singleton_self u⟩ : OnePoint ↥T.1),
        OnePoint.some (0 : ℝ))).1 rfl with e | ⟨-, e | e⟩
    · exact OnePoint.infty_ne_coe _ (congrArg Prod.fst e)
    · exact OnePoint.coe_ne_infty _ e
    · exact OnePoint.coe_ne_infty _ e

/-- Non-example: the pairing from the one-point `ℤˣ`-prespectrum to the sphere one has injective
adjoints but is no loop pairing, since `S^T` has a loop that is not constant for a line `T`.
See more: Schwede, Global homotopy theory, equation (3.1.28), unnumbered definition preceding
Proposition 3.1.30.
Catalogue: ht-def-loop-isomorphism. -/
theorem exists_injective_pairing_not_isLoop :
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℝ U) (𝒰 : GUniverse ℤˣ U)
      (X Y : GPrespectrum.{0, 0, 0} 𝒰) (P : Y.Pairing X (∞ : OnePoint ℝ) fun _ s => s),
      (∀ W, Function.Injective fun y : Y.space W => (P.map W).curry y) ∧ ¬ P.IsLoop := by
  let Y : GPrespectrum.{0, 0, 0} signRealUniverse :=
    { space := fun _ => PUnit
      base := fun _ => PUnit.unit
      structureMap := fun _ _ _ => ContinuousMap.const _ PUnit.unit
      structureMap_base := fun _ _ _ _ => rfl
      structureMap_infty := fun _ _ _ _ => rfl
      structureMap_self := fun _ _ => rfl
      structureMap_trans := fun _ _ _ _ _ _ _ _ => rfl
      act := fun _ _ x => x
      continuous_act := fun _ => continuous_snd
      act_one := fun _ _ => rfl
      act_mul := fun _ _ _ _ => rfl
      act_base := fun _ _ => rfl
      structureMap_act := fun _ _ _ _ _ _ _ _ => rfl }
  let P : Y.Pairing signSphere (∞ : OnePoint ℝ) fun _ s => s :=
    { map := fun W => .const _ (signSphere.base W)
      map_base := fun _ _ => rfl
      map_infty := fun _ _ => rfl
      map_act := fun W g _ _ => (signSphere.act_base W g).symm
      map_structureMap := fun V W h _ r _ => (signSphere.structureMap_base V W h r).symm }
  refine ⟨_, _, _, _, _, Y, P, fun W _ _ _ => rfl, fun hP => ?_⟩
  obtain ⟨u, hu0, hu⟩ := signRealUniverse.exists_fixed
  let T := lineIndex signRealUniverse u fun g => ⟨1, by rw [hu, one_smul]⟩
  let ℓ : ContinuousMap.BasedMap (∞ : OnePoint ℝ) (signSphere.base T) :=
    ⟨⟨fun s => lineSphere hu0 s, (lineSphere hu0).continuous⟩, rfl⟩
  obtain ⟨y, hy⟩ := (hP T).bijective.surjective ℓ
  have h1 : (∞ : OnePoint ↥T.1) = lineSphere hu0 ((0 : ℝ) : OnePoint ℝ) :=
    congrArg (fun f : ContinuousMap.BasedMap (∞ : OnePoint ℝ) (signSphere.base T) =>
      f.1 ((0 : ℝ) : OnePoint ℝ)) hy
  exact OnePoint.infty_ne_coe _ h1

/-- `C₂` acts on `S^{V × ℝ}` through `U` at finite points, trivially on `ℝ`. -/
theorem suspSphere_act_coe (W : signRealUniverse.indexingSet) (g : ℤˣ) (x : ↥W.1) (t : ℝ) :
    (suspSphere signRealUniverse).act W g (.some (x, t)) =
      .some (⟨signRealUniverse.act g x, W.2.2 g x x.2⟩, t) :=
  rfl

/-- `C₂` acting on the circle `S¹ = ℝ ∪ {∞}` by the sign, `t ↦ g t`. -/
def signCircle (g : ℤˣ) (s : OnePoint ℝ) : OnePoint ℝ :=
  OnePoint.map (fun t : ℝ => ((g : ℤ) : ℝ) * t) s

/-- `-1` acting on a finite point of the circle by `signCircle`. -/
theorem signCircle_neg_one (t : ℝ) : signCircle (-1) (.some t) = .some (-t) :=
  congrArg OnePoint.some (show (((-1 : ℤˣ) : ℤ) : ℝ) * t = -t by rw [negOne_val, neg_one_mul])

/-- The sign flip `(v, t) ↦ (v, -t)` of `S^{V × ℝ}`. -/
def flipSusp (W : signRealUniverse.indexingSet) :
    C(OnePoint (↥W.1 × ℝ), OnePoint (↥W.1 × ℝ)) :=
  ⟨((Homeomorph.refl ↥W.1).prodCongr (Homeomorph.neg ℝ)).onePointCongr,
    ((Homeomorph.refl ↥W.1).prodCongr (Homeomorph.neg ℝ)).onePointCongr.continuous⟩

/-- The circle coordinate `t` of a finite point `(v, t)` of `S^{V × ℝ}`, `0` at `∞`. -/
def circleCoord {W : signRealUniverse.indexingSet} (z : OnePoint (↥W.1 × ℝ)) : ℝ :=
  z.elim 0 Prod.snd

/-- `1 + σ` is not the zero subspace. -/
theorem regLevel_ne_bot : regLevel.1 ≠ ⊥ := fun h => trivVec_ne_zero
  ((Submodule.mem_bot ℝ).1 (h ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))

/-- The midpoint `½ ∈ I`, where the pinch loop passes through `0 ∈ S¹`. -/
def halfI : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The level `σ ⊕ 1 = T ⊕ V`, `T = σ` the sign line, `V = ℝ v₀` the trivial line. -/
abbrev signTrivLevel : signRealUniverse.indexingSet := supIndex signLine trivLine

/-- `S¹ × (S¹)¹ ≅ (S¹)²`, `(s, y) ↦ (s, y₀)`. -/
def consHomeo : OnePoint ℝ × (Fin 1 → OnePoint ℝ) ≃ₜ (Fin 2 → OnePoint ℝ) where
  toEquiv := Fin.consEquiv fun _ => OnePoint ℝ
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_fst
    · exact (continuous_apply j).comp continuous_snd
  continuous_invFun :=
    (continuous_apply 0).prodMk (continuous_pi fun j => continuous_apply j.succ)

/-- `C₂` acting on `(S¹)²` by the sign on the last coordinate only: `S¹ ∧ S^σ`. -/
def signTail (g : ℤˣ) (z : Fin 2 → OnePoint ℝ) : Fin 2 → OnePoint ℝ :=
  Fin.cons (α := fun _ => OnePoint ℝ) (z 0) (signCube 1 g (Fin.tail z))

/-- Remark: the sign line `σ` does not contain `T = ℝ v₀`, a fact about spans. -/
theorem trivLine_not_le_signLine : ¬ trivLine.1 ≤ signLine.1 :=
  fun h => trivVec_not_mem_signLine (h (Submodule.mem_span_singleton_self trivVec))

/-- The map `(x, s) ↦ (0, s)`, forgetting the sphere coordinate. -/
def pairForgetX (W : signRealUniverse.indexingSet) :
    C(signSphere.space W × OnePoint ℝ, (suspSphere signRealUniverse).space W) :=
  (smashCircle W.1).comp ⟨fun x => (.some 0, x.2), by fun_prop⟩

/-- Remark: `pairForgetX` does not send `{∞} × S¹` to the basepoint (`coe ≠ ∞`); the clause
`map_base` can fail, away from the witness. -/
theorem pairForgetX_not_map_base :
    ¬ ∀ W s, pairForgetX W (signSphere.base W, s) = (suspSphere signRealUniverse).base W :=
  fun h => OnePoint.coe_ne_infty _ (h regLevel (.some 0))

/-- The map `(x, s) ↦ (x, 0)`, forgetting the circle coordinate. -/
def pairForgetS (W : signRealUniverse.indexingSet) :
    C(signSphere.space W × OnePoint ℝ, (suspSphere signRealUniverse).space W) :=
  (smashCircle W.1).comp ⟨fun x => (x.1, .some 0), by fun_prop⟩

/-- Remark: `pairForgetS` does not send `S^V × {∞}` to the basepoint (`coe ≠ ∞`); the clause
`map_infty` can fail, away from the witness. -/
theorem pairForgetS_not_map_infty :
    ¬ ∀ W x, pairForgetS W (x, ∞) = (suspSphere signRealUniverse).base W :=
  fun h => OnePoint.coe_ne_infty _ (h regLevel (.some 0))

/-- The constant function at the finite point `(0, 0)`. -/
def constSusp (_ : OnePoint ↥(regLevel.1 ⊓ trivLine.1ᗮ) × ((Fin 1 → OnePoint ℝ) × OnePoint ℝ)) :
    (suspSphere signRealUniverse).space regLevel :=
  .some 0

/-- Remark: `constSusp` does not send `{∞} × (S¹)¹ × S¹` to the basepoint (`coe ≠ ∞`); the
clause `infty` can fail, away from the witness. -/
theorem constSusp_not_infty :
    ¬ ∀ w, constSusp (∞, w) = (suspSphere signRealUniverse).base regLevel :=
  fun h => OnePoint.coe_ne_infty _ (h (fun _ => ∞, ∞))

/-- Remark: `σ ≠ σ ⊕ ℝ v₀`, a fact about spans. -/
theorem signLine_ne_sup : signLine.1 ≠ signLine.1 ⊔ trivLine.1 := fun h =>
  trivLine_not_le_signLine (le_sup_right.trans h.ge)

/-- Remark: the line `ℝ v₀` is not orthogonal to itself (`Submodule.isOrtho_self`). -/
theorem trivLine_not_ortho_self : ¬ trivLine.1 ⟂ trivLine.1 := fun h => trivVec_ne_zero
  ((Submodule.mem_bot ℝ).1 (Submodule.isOrtho_self.1 h ▸ Submodule.mem_span_singleton_self _))

/-- The pinch loop at `½` is at a finite point of `S¹`. -/
theorem circleQuot_halfI_ne_infty : circleQuot halfI ≠ ∞ := by
  rw [Ne, circleQuot_eq_infty_iff]
  norm_num [halfI]

set_option synthInstance.maxHeartbeats 200000 in
/-- First theorem (Schwede, *Global homotopy theory*, p. 233), at `unitRep`: the map
`S^σ × S¹ → S^{1+σ}` is a quotient map that identifies exactly the points of the wedge
`S^σ ∨ S¹`, so it induces a homeomorphism `S^σ ∧ S¹ ≅ S^{1+σ}` (its equivariance is the field
`map_act`). -/
theorem unitRep_isSmash : IsQuotientMap unitRep.toFun ∧
    ∀ x x' : OnePoint ↥(regLevel.1 ⊓ trivLine.1ᗮ) × (Fin 1 → OnePoint ℝ),
    unitRep.toFun x = unitRep.toFun x' ↔
      x = x' ∨ ((x.1 = ∞ ∨ x.2 0 = ∞) ∧ (x'.1 = ∞ ∨ x'.2 0 = ∞)) := by
  refine ⟨?_, unitRep_eq_iff⟩
  · have := regLevel.2.1
    have : T2Space (signSphere.space regLevel) := inferInstanceAs (T2Space (OnePoint ↥regLevel.1))
    have : CompleteSpace ↥trivLine.1 := by
      have := trivLine.2.1
      exact FiniteDimensional.complete ℝ _
    refine IsClosedMap.isQuotientMap unitRep.toFun.continuous.isClosedMap
      unitRep.toFun.continuous fun z => ?_
    induction z using OnePoint.rec with
    | infty => exact ⟨(∞, fun _ => ∞), unitRep.map_infty _⟩
    | coe z =>
      have hz : (z : WithLp 2 (↥realInfty × ↥realInfty)) ∈
          trivLine.1 ⊔ trivLine.1ᗮ ⊓ regLevel.1 := by
        rw [Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (K₂ := regLevel.1)
          (le_sup_left : trivLine.1 ≤ trivLine.1 ⊔ signLine.1)]
        exact z.2
      obtain ⟨t, ht, c, hc, htc⟩ := Submodule.mem_sup.1 hz
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 ht
      refine ⟨(.some ⟨c, Submodule.mem_inf.2 ⟨(Submodule.mem_inf.1 hc).2,
        (Submodule.mem_inf.1 hc).1⟩⟩, fun _ => .some s), ?_⟩
      rw [unitRep_apply]
      exact congrArg OnePoint.some (Subtype.ext htc)

/-- The pairing `S^V × S¹ → S^V ∧ S¹ = (Σ^∞ S¹)(V)` of the sphere `C₂`-prespectrum with the circle
(trivial action), the `X ∧ S¹` of the suspension map (3.1.29) for `X = S`. The source defines
the suspension spectrum in Schwede, *Global homotopy theory*, Example 3.1.42, p. 257, with value
`S^V ∧ A` at `V`. Here `G = C₂`, `A = S¹`, and the `C₂`-universe is `ℝ^∞ ⊕ (ℝ^∞)^σ`. -/
def signSuspPairing : signSphere.Pairing (suspSphere signRealUniverse) (∞ : OnePoint ℝ)
    fun _ s => s :=
  suspPairing signRealUniverse

/-- At `signSuspPairing`, each level map `S^V × S¹ → S^{V × ℝ}` is a quotient map identifying
exactly the wedge `S^V ∨ S¹` (the module's `IsSmash`). This renders the defining equation of
Example 3.1.42 (Schwede, *Global homotopy theory*) for `A = S¹`, a convention. -/
theorem signSuspPairing_isSmash : signSuspPairing.IsSmash :=
  suspPairing_isSmash signRealUniverse

/-- A smash pairing exists over a nontrivial group and a universe with an indexing space: both
the base point of each level and that of the circle are collapsed. -/
theorem exists_isSmash_pairing :
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℝ U) (𝒰 : GUniverse ℤˣ U)
      (_ : 𝒰.indexingSet) (X Z : GPrespectrum.{0, 0, 0} 𝒰)
      (P : X.Pairing Z (∞ : OnePoint ℝ) fun _ s => s), P.IsSmash :=
  ⟨_, _, _, _, trivLine, _, _, signSuspPairing, signSuspPairing_isSmash⟩

/-- Value row: `signSuspPairing` at finite points is `(x, t) ↦ (x, t)`. -/
theorem signSuspPairing_coe (W : signRealUniverse.indexingSet) (x : ↥W.1) (t : ℝ) :
    signSuspPairing.map W (.some x, .some t) = .some (x, t) :=
  rfl

/-- Value row: the suspension map (3.1.29) at `signSuspPairing` sends `[unitRep]` to the class of
`(b, s, t) ↦ (s v₀ + b, t)`, the new circle last. -/
theorem signSuspPairing_classMap :
    signSuspPairing.classMap ⊤ trivLine 1 (Fin.last 1) unitRep.cls =
        (signSuspPairing.suspRep (Fin.last 1) unitRep).cls ∧
      ∀ (b : ↥(regLevel.1 ⊓ trivLine.1ᗮ)) (s t : ℝ),
        (signSuspPairing.suspRep (Fin.last 1) unitRep).toFun
            (.some b, Fin.snoc (α := fun _ => OnePoint ℝ) (fun _ => .some s) (.some t)) =
          .some (⟨s • trivVec + b, mem_regLevel s b⟩, t) := by
  have hg : ∀ (p : OnePoint ↥(regLevel.1 ⊓ trivLine.1ᗮ)) (y : Fin 1 → OnePoint ℝ)
      (s : OnePoint ℝ), (signSuspPairing.suspRep (Fin.last 1) unitRep).toFun
        (p, Fin.snoc (α := fun _ => OnePoint ℝ) y s) =
      signSuspPairing.map regLevel (unitRep.toFun (p, y), s) := fun p y s => by
    simp only [Pairing.suspRep, levelSuspRep, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Fin.removeNth_last, Fin.init_snoc, Fin.snoc_last]
  refine ⟨signSuspPairing.classMap_cls _ _ hg, fun b s t => ?_⟩
  rw [hg]
  rfl

/-- At `x = (0, e₀) ∈ 1 + σ`, where `C₂` acts by the sign, `-1` moves the value `(x, t)` of the
pairing to its value `(-x, t)` at `-x`, and the two values differ. -/
theorem signSuspPairing_act_signVec (t : ℝ) :
    (suspSphere signRealUniverse).act regLevel (-1)
        (signSuspPairing.map regLevel (.some signVecReg, .some t)) =
      signSuspPairing.map regLevel (.some (-signVecReg), .some t) ∧
    signSuspPairing.map regLevel (.some (-signVecReg), .some t) ≠
      signSuspPairing.map regLevel (.some signVecReg, .some t) := by
  refine ⟨?_, fun h => ?_⟩
  · change (suspSphere signRealUniverse).act regLevel (-1) (.some (signVecReg, t)) =
      .some (-signVecReg, t)
    rw [suspSphere_act_coe]
    exact congrArg OnePoint.some (Prod.ext (Subtype.ext signVec_act_neg_one) rfl)
  · exact neg_signVec_ne (congrArg (fun z : ↥regLevel.1 × ℝ =>
      (z.1 : WithLp 2 (↥realInfty × ↥realInfty))) (OnePoint.coe_injective h))

/-- The zero pairing `S ∧ S¹ → ΣS`, constant at the basepoint. -/
def zeroPairing : signSphere.Pairing (suspSphere signRealUniverse) (∞ : OnePoint ℝ)
    fun _ s => s where
  map _ := .const _ ∞
  map_base _ _ := rfl
  map_infty _ _ := rfl
  map_act _ _ _ _ := rfl
  map_structureMap _ _ _ _ _ _ := rfl

/-- `IsSmash` fails at the zero pairing: it identifies `(0, 0)` with `(0, 1)`, off the wedge. -/
theorem zeroPairing_not_isSmash : ¬ zeroPairing.IsSmash := fun h => by
  rcases ((h regLevel).2 (.some 0, .some 0) (.some 0, .some 1)).1 rfl with e | ⟨e | e, -⟩
  · exact zero_ne_one (OnePoint.coe_injective (congrArg Prod.snd e))
  · exact OnePoint.coe_ne_infty _ e
  · exact OnePoint.coe_ne_infty _ e

/-- The clause `map_act` bites at `signSuspPairing`: with `C₂` acting on `S¹` by the sign
(`signCircle` in place of the trivial action), the pairing is not equivariant. -/
theorem signSuspPairing_not_map_act_signCircle : ¬ ∀ W g x s,
    signSuspPairing.map W (signSphere.act W g x, signCircle g s) =
      (suspSphere signRealUniverse).act W g (signSuspPairing.map W (x, s)) := by
  intro h
  have e := h regLevel (-1) (.some 0) (.some 1)
  have L := (congrArg₂ (fun a b => signSuspPairing.map regLevel (a, b)) (signSphere_act_coe (-1) 0)
    (signCircle_neg_one 1)).symm.trans e
  have R := (congrArg ((suspSphere signRealUniverse).act regLevel (-1))
    (signSuspPairing_coe regLevel 0 1)).trans (suspSphere_act_coe regLevel (-1) 0 1)
  have e' := congrArg Prod.snd (OnePoint.coe_injective
    (((signSuspPairing_coe regLevel _ _).symm.trans L).trans R))
  norm_num at e'

/-- Competitor for `map_act`: no pairing for the sign action on `S¹` (`signCircle`) has the level
maps of `signSuspPairing`. -/
theorem not_pairing_signCircle : ¬ ∃ P : signSphere.Pairing (suspSphere signRealUniverse)
    (∞ : OnePoint ℝ) signCircle, P.map = signSuspPairing.map :=
  fun ⟨P, hP⟩ => signSuspPairing_not_map_act_signCircle fun W g x s => by
    rw [← hP]
    exact P.map_act W g x s

open Classical in
/-- The competitor for `map_structureMap`: the canonical pairing at the zero level, and the
canonical pairing followed by the flip `t ↦ -t` of the circle at every other level. -/
def flippedPair (W : signRealUniverse.indexingSet) :
    C(signSphere.space W × OnePoint ℝ, (suspSphere signRealUniverse).space W) :=
  if W.1 = ⊥ then smashCircle W.1 else (flipSusp W).comp (smashCircle W.1)

/-- Competitor for `map_structureMap`: `flippedPair` does not commute with the structure maps
`S^0 ∧ S^{1+σ} → S^{1+σ}`. -/
theorem flippedPair_not_map_structureMap : ¬ ∀ V W h x r s,
    flippedPair W (signSphere.structureMap V W h (x, r), s) =
      (suspSphere signRealUniverse).structureMap V W h (flippedPair V (x, s), r) := by
  intro H
  have e := H botIndex regLevel bot_le (.some 0) (.some 0) (.some 1)
  have h0 : flippedPair botIndex = smashCircle (botIndex (𝒰 := signRealUniverse)).1 :=
    if_pos rfl
  have h1 : flippedPair regLevel = (flipSusp regLevel).comp (smashCircle regLevel.1) :=
    if_neg regLevel_ne_bot
  have L := (congrArg (fun f : C(_, _) =>
    f (signSphere.structureMap botIndex regLevel bot_le (.some 0, .some 0), .some 1)) h1).symm.trans
      e
  have R := congrArg (fun z => (suspSphere signRealUniverse).structureMap botIndex regLevel bot_le
    (z, .some 0)) (congrArg (fun f : C(_, _) => f (.some 0, .some 1)) h0)
  have e' := congrArg (circleCoord (W := regLevel)) (L.trans R)
  change -(1 : ℝ) = 1 at e'
  norm_num at e'

/-- The suspension `f ∧ S¹` of `f = unitRep`, `(p, (c, y)) ↦ (f(p, c), y) ∈ S^{1+σ} ∧ S¹`, a
representative of `ΣS = S ∧ S¹` on the cube frame `((S¹)¹ × S¹, fat wedge ∪ (S¹)¹ × {∞})`. -/
def suspUnitRep : (suspSphere signRealUniverse).CRep ⊤ trivLine ({∞} : Set (OnePoint ℝ))
    (fun _ y => y) 1 regLevel where
  le := le_sup_left
  toFun := (smashCircle regLevel.1).comp
    ⟨fun x => (unitRep.toFun (x.1, x.2.1), x.2.2), by fun_prop⟩
  map_infty w := by
    show smashCircle _ (unitRep.toFun (∞, w.1), w.2) = ∞
    rw [unitRep.map_infty]
    rfl
  map_base p w hw := by
    show smashCircle _ (unitRep.toFun (p, w.1), w.2) = ∞
    rcases hw with ⟨j, hj⟩ | hy
    · rw [unitRep.map_base p w.1 ⟨j, hj⟩]
      rfl
    · rw [Set.mem_singleton_iff.1 hy]
      exact signSuspPairing.map_infty regLevel _
  map_act g hg p q w hq := by
    show smashCircle _ (unitRep.toFun (.some q, w.1), w.2) =
      (suspSphere signRealUniverse).act regLevel g
        (smashCircle _ (unitRep.toFun (.some p, w.1), w.2))
    exact (congrArg (fun z => smashCircle regLevel.1 (z, w.2))
      (unitRep.map_act g hg p q w.1 hq)).trans (signSuspPairing.map_act regLevel g _ _)

/-- Value row: `suspUnitRep` is `f ∧ S¹` at `f = unitRep`: its value at `(p, (c, y))` is
`(f(p, c), y)`, the pairing of `signSuspPairing`. -/
theorem suspUnitRep_apply (p : OnePoint ↥(regLevel.1 ⊓ trivLine.1ᗮ)) (c : Fin 1 → OnePoint ℝ)
    (y : OnePoint ℝ) : suspUnitRep.toFun (p, (c, y)) = signSuspPairing.map regLevel
      (unitRep.toFun (p, c), y) :=
  rfl

/-- `suspUnitRep` vanishes where its circle coordinate `c₀` is `∞`. -/
theorem suspUnitRep_cube (p : OnePoint ↥(regLevel.1 ⊓ trivLine.1ᗮ)) (c : Fin 1 → OnePoint ℝ)
    (y : OnePoint ℝ) (h : c 0 = ∞) :
    suspUnitRep.toFun (p, (c, y)) = (suspSphere signRealUniverse).base regLevel :=
  suspUnitRep.map_base p (c, y) (Or.inl ⟨0, h⟩)

/-- The pinch function: the value at `t = ½` of the loop `t ↦ (f ∧ S¹)(p, (c[0 ↦ q t], y))` of
`f ∧ S¹`, `f = unitRep`, `q : I → S¹` the collapse, in the circle coordinate `0`; the term is the
module's `StableRep.isPinchFun_loopAt` at `suspUnitRep`. With `m = 1` the fat-wedge half of the
clause `base` is vacuous (`Fin 1` has no `j ≠ 0`); that clause is carried by `B = {∞}`. The
construction is ours; the nearest the source has is the bijection (3.1.10), Schwede, *Global
homotopy theory*, p. 233, which reads a representative as a loop. Here `X = Σ^∞ S¹`, `A = S¹`
with `B = {∞}`, `f = unitRep`, `t = ½`. -/
theorem unitPinch : IsPinchFun (suspSphere signRealUniverse) ⊤ trivLine
    ({∞} : Set (OnePoint ℝ)) (fun _ y => y) (0 : Fin 1) regLevel
    fun z => loopOf 0 suspUnitRep.toFun suspUnitRep_cube z halfI :=
  suspUnitRep.isPinchFun_loopAt 0 halfI

/-- Value row: the pinch function is `f ∧ S¹` with its circle coordinate set to `q(½)`. -/
theorem unitPinch_apply (p : OnePoint ↥(regLevel.1 ⊓ trivLine.1ᗮ)) (c : Fin 1 → OnePoint ℝ)
    (y : OnePoint ℝ) : loopOf 0 suspUnitRep.toFun suspUnitRep_cube (p, (c, y)) halfI =
      suspUnitRep.toFun (p, (Function.update c 0 (circleQuot halfI), y)) :=
  rfl

/-- First theorem, at `unitPinch`: at a finite `p = b` and a finite `y`, the pinch function takes
the value `(x v₀ + b, y)`, where `q(½) = x` is the finite point at which the loop crosses. -/
theorem unitPinch_value : ∃ x : ℝ, circleQuot halfI = .some x ∧
    ∀ (b : ↥(regLevel.1 ⊓ trivLine.1ᗮ)) (c : Fin 1 → OnePoint ℝ) (y : ℝ),
      loopOf 0 suspUnitRep.toFun suspUnitRep_cube (.some b, (c, .some y)) halfI =
        .some (⟨x • trivVec + b, mem_regLevel x b⟩, y) := by
  obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 circleQuot_halfI_ne_infty
  refine ⟨x, hx.symm, fun b c y => ?_⟩
  have hc : Function.update c 0 (circleQuot halfI) = fun _ => .some x :=
    funext fun j => by rw [Fin.fin_one_eq_zero j, Function.update_self, hx]
  change suspUnitRep.toFun (.some b, (Function.update c 0 (circleQuot halfI), .some y)) = _
  rw [hc]
  rfl

/-- Value row: the pinch function at a finite point `p` and finite `y` is not the basepoint. -/
theorem unitPinch_coe (b : ↥(regLevel.1 ⊓ trivLine.1ᗮ)) (c : Fin 1 → OnePoint ℝ) (y : ℝ) :
    loopOf 0 suspUnitRep.toFun suspUnitRep_cube (.some b, (c, .some y)) halfI ≠
      (suspSphere signRealUniverse).base regLevel := by
  obtain ⟨x, -, hv⟩ := unitPinch_value
  rw [hv]
  exact OnePoint.coe_ne_infty _

/-- At `p = (0, e₀) ∈ σ`, where `C₂` acts by the sign, `-1` moves the value of the pinch function
to its value at `-p`, and the two values differ. -/
theorem unitPinch_act_signPt (c : Fin 1 → OnePoint ℝ) (y : ℝ) :
    (suspSphere signRealUniverse).act regLevel (-1)
        (loopOf 0 suspUnitRep.toFun suspUnitRep_cube (.some signPt, (c, .some y)) halfI) =
      loopOf 0 suspUnitRep.toFun suspUnitRep_cube (.some (-signPt), (c, .some y)) halfI ∧
    loopOf 0 suspUnitRep.toFun suspUnitRep_cube (.some (-signPt), (c, .some y)) halfI ≠
      loopOf 0 suspUnitRep.toFun suspUnitRep_cube (.some signPt, (c, .some y)) halfI := by
  refine ⟨(unitPinch.act (-1) (Subgroup.mem_top _) signPt (-signPt) c (.some y)
    signVec_act_neg_one.symm).symm, fun h => ?_⟩
  obtain ⟨x, -, hv⟩ := unitPinch_value
  rw [hv, hv] at h
  exact neg_signPt_ne
    (join_inj (congrArg Subtype.val (congrArg Prod.fst (OnePoint.coe_injective h)))).2

/-- The clause `update` bites at `f ∧ S¹`: `f ∧ S¹` itself reads the circle coordinate `0`. -/
theorem suspUnitRep_not_update : ¬ ∀ p c y s,
    suspUnitRep.toFun (p, (Function.update c 0 s, y)) = suspUnitRep.toFun (p, (c, y)) := by
  intro h
  have e := h (.some 0) (fun _ => .some 1) (.some 1) ∞
  have L := (suspUnitRep_cube _ _ _ (by rw [Function.update_self])).symm.trans e
  have R := (suspUnitRep_apply _ _ _).trans ((congrArg (fun z => signSuspPairing.map regLevel
    (z, .some 1)) (unitRep_apply 1 0)).trans (signSuspPairing_coe _ _ _))
  exact OnePoint.coe_ne_infty _ (L.trans R).symm

/-- Competitor for `update`: `f ∧ S¹` itself is no pinch function in the coordinate `0`. -/
theorem suspUnitRep_not_isPinchFun : ¬ IsPinchFun (suspSphere signRealUniverse) ⊤ trivLine
    ({∞} : Set (OnePoint ℝ)) (fun _ y => y) (0 : Fin 1) regLevel suspUnitRep.toFun :=
  fun h => suspUnitRep_not_update h.update

/-- The clause `base` bites at `unitPinch`: with all of `A = S¹` collapsed (`B = A` in place of
`{∞}`), the pinch function does not send `B` to the basepoint. -/
theorem unitPinch_not_base_univ : ¬ ∀ p c y, ((∃ j, j ≠ (0 : Fin 1) ∧ c j = ∞) ∨
    y ∈ (Set.univ : Set (OnePoint ℝ))) →
      loopOf 0 suspUnitRep.toFun suspUnitRep_cube (p, (c, y)) halfI =
        (suspSphere signRealUniverse).base regLevel :=
  fun h => unitPinch_coe 0 (fun _ => ∞) 1 (h _ _ _ (Or.inr trivial))

/-- Competitor for `base`: with `B = A = S¹`, the pinch function is no pinch function. -/
theorem unitPinch_not_isPinchFun_univ : ¬ IsPinchFun (suspSphere signRealUniverse) ⊤ trivLine
    (Set.univ : Set (OnePoint ℝ)) (fun _ y => y) (0 : Fin 1) regLevel
    fun z => loopOf 0 suspUnitRep.toFun suspUnitRep_cube z halfI :=
  fun h => unitPinch_not_base_univ h.base

/-- The clause `act` bites at `unitPinch`: with `C₂` acting on `A = S¹` by the sign (`signCircle` in
place of the trivial action), the pinch function is not equivariant. -/
theorem unitPinch_not_act_signCircle : ¬ ∀ g ∈ (⊤ : Subgroup ℤˣ),
    ∀ (p q : ↥(regLevel.1 ⊓ trivLine.1ᗮ)) c y,
      (q : WithLp 2 (↥realInfty × ↥realInfty)) = signRealUniverse.act g p →
        loopOf 0 suspUnitRep.toFun suspUnitRep_cube (.some q, (c, signCircle g y)) halfI =
          (suspSphere signRealUniverse).act regLevel g
            (loopOf 0 suspUnitRep.toFun suspUnitRep_cube (.some p, (c, y)) halfI) := by
  intro h
  obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 circleQuot_halfI_ne_infty
  have hc : Function.update (fun _ : Fin 1 => (∞ : OnePoint ℝ)) 0 (circleQuot halfI) =
      fun _ => .some x :=
    funext fun j => by rw [Fin.fin_one_eq_zero j, Function.update_self, hx]
  have e := h (-1) (Subgroup.mem_top _) 0 0 (fun _ => ∞) (.some 1)
    (by rw [ZeroMemClass.coe_zero, map_zero])
  have val : ∀ y : ℝ, loopOf 0 suspUnitRep.toFun suspUnitRep_cube
      (.some 0, ((fun _ => ∞), .some y)) halfI =
      (.some (⟨x • trivVec +
        ((0 : ↥(regLevel.1 ⊓ trivLine.1ᗮ)) : WithLp 2 (↥realInfty × ↥realInfty)),
          mem_regLevel x 0⟩, y) :
        OnePoint (↥regLevel.1 × ℝ)) := fun y =>
    (unitPinch_apply _ _ _).trans ((congrArg (fun c => suspUnitRep.toFun (.some 0, (c, .some y)))
      hc).trans ((suspUnitRep_apply _ _ _).trans ((congrArg (fun z => signSuspPairing.map regLevel
        (z, .some y)) (unitRep_apply x 0)).trans (signSuspPairing_coe _ _ _))))
  have L := (congrArg (fun y => loopOf 0 suspUnitRep.toFun suspUnitRep_cube
    (.some 0, ((fun _ => ∞), y)) halfI) (signCircle_neg_one 1)).symm.trans e
  have e2 := ((val (-1)).symm.trans L).trans ((congrArg
    ((suspSphere signRealUniverse).act regLevel (-1)) (val 1)).trans (suspSphere_act_coe _ _ _ _))
  have e' := congrArg Prod.snd (OnePoint.coe_injective e2)
  norm_num at e'

/-- Competitor for `act`: for the sign action on `A = S¹` (`signCircle`), the pinch function is no
pinch function. -/
theorem unitPinch_not_isPinchFun_signCircle : ¬ IsPinchFun (suspSphere signRealUniverse) ⊤
    trivLine ({∞} : Set (OnePoint ℝ)) signCircle (0 : Fin 1) regLevel
    fun z => loopOf 0 suspUnitRep.toFun suspUnitRep_cube z halfI :=
  fun h => unitPinch_not_act_signCircle h.act

/-- The `C₂`-fixed line `ℝ v₀`, `v₀ = (e₀, 0)`, split off `T' = σ ⊕ ℝ v₀` over `T = σ`, with the
coordinate `ℝ v₀ ≅ ℝ`, `t v₀ ↦ t`. The source fixes such a line, spanned by a fixed unit
vector, in Schwede, *Global homotopy theory*, p. 233. Here `G = C₂`, `V = 1 + σ` inside
`ℝ^∞ ⊕ (ℝ^∞)^σ`, and we read `T := V⊥ = σ`, `T' := V`. -/
def trivLineData : LineData signLine signTrivLevel where
  V := trivLine
  hT := rfl
  hTV := Submodule.isOrtho_span.2 fun u hu v hv => by
    rw [Set.mem_singleton_iff] at hu hv; subst hu hv; exact signVec_inner_trivVec
  e := (ContinuousLinearEquiv.toSpanNonzeroSingleton ℝ trivVec trivVec_ne_zero).toHomeomorph.symm
  fix g v hv := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [_root_.map_smul, trivVec_fixed]

/-- Value row: the coordinate of `trivLineData` sends `t` to `t v₀`. -/
theorem trivLineData_e_symm (t : ℝ) :
    (trivLineData.e.symm t : WithLp 2 (↥realInfty × ↥realInfty)) = t • trivVec :=
  rfl

section Generic

variable {G : Type w₁} [Group G] [TopologicalSpace G] {U : Type u₁} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : GUniverse G U} {T T' : 𝒰.indexingSet}

/-- The decomposition `ℝ ⊕ T ≅ T'`, `(t, v) ↦ e⁻¹ t + v`, of a line datum: it lands in `T'`, it is
injective, it is onto `T'`, and it commutes with `G`, which acts on `ℝ` trivially. -/
theorem LineData.decomp (L : LineData T T') :
    (∀ (t : ℝ) (v : ↥T.1), ((L.e.symm t : U) + v) ∈ T'.1) ∧
    Function.Injective (fun x : ℝ × ↥T.1 => (L.e.symm x.1 : U) + x.2) ∧
    (∀ z ∈ T'.1, ∃ (t : ℝ) (v : ↥T.1), (L.e.symm t : U) + v = z) ∧
    ∀ g (t : ℝ) (v : U), 𝒰.act g ((L.e.symm t : U) + v) = L.e.symm t + 𝒰.act g v := by
  refine ⟨fun t v => L.hT ▸ add_mem (Submodule.mem_sup_right (L.e.symm t).2)
      (Submodule.mem_sup_left v.2), fun x y hxy => ?_, fun z hz => ?_,
    fun g t v => by rw [map_add, L.fix g _ (L.e.symm t).2]⟩
  · have hxy' : (L.e.symm x.1 : U) + x.2 = L.e.symm y.1 + y.2 := hxy
    have hd : (L.e.symm x.1 : U) - L.e.symm y.1 = (y.2 : U) - x.2 := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm (y.2 : U), hxy']
    have h0 := Submodule.disjoint_def.1 L.hTV.disjoint _
      (Submodule.sub_mem _ y.2.2 x.2.2) (hd ▸ Submodule.sub_mem _ (L.e.symm x.1).2 (L.e.symm y.1).2)
    have h1 : L.e.symm x.1 = L.e.symm y.1 := Subtype.ext (sub_eq_zero.1 (hd.trans h0))
    exact Prod.ext (L.e.symm.injective h1) (Subtype.ext (sub_eq_zero.1 h0).symm)
  · rw [L.hT] at hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
    exact ⟨L.e ⟨b, hb⟩, ⟨a, ha⟩, by rw [Homeomorph.symm_apply_apply, add_comm]⟩

end Generic

/-- First theorem (Schwede, p. 233), at `trivLineData`: the map
`(t, v) ↦ e⁻¹ t + v = t v₀ + v` is injective and onto `σ ⊕ ℝ v₀`, and `-1 ∈ C₂` acts on it by
`(t, v) ↦ (t, -v)`. -/
theorem trivLineData_decomp :
    Function.Injective (fun x : ℝ × ↥signLine.1 =>
      (trivLineData.e.symm x.1 : WithLp 2 (↥realInfty × ↥realInfty)) + x.2) ∧
    (∀ z ∈ signTrivLevel.1, ∃ (t : ℝ) (v : ↥signLine.1),
      (trivLineData.e.symm t : WithLp 2 (↥realInfty × ↥realInfty)) + v = z) ∧
    ∀ (t : ℝ) (v : ↥signLine.1), signRealUniverse.act (-1)
      ((trivLineData.e.symm t : WithLp 2 (↥realInfty × ↥realInfty)) + v) =
        trivLineData.e.symm t - v := by
  refine ⟨(LineData.decomp trivLineData).2.1, (LineData.decomp trivLineData).2.2.1,
    fun t v => ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 v.2
  rw [trivLineData_e_symm, ← hc, map_add, _root_.map_smul, _root_.map_smul, trivVec_fixed,
    signVec_act_neg_one, smul_neg, sub_eq_add_neg]

/-- The clause `fix` bites on `σ`: the sign line `σ` in place of `ℝ v₀`; `-1` does not fix it
pointwise. -/
theorem signLine_not_fix : ¬ ∀ g, ∀ v ∈ signLine.1, signRealUniverse.act g v = v := by
  intro h
  have e := h (-1) signVec (Submodule.mem_span_singleton_self _)
  rw [signVec_act, negOne_val, neg_one_smul] at e
  exact signVec_ne_zero (eq_zero_of_neg_eq e)

/-- Competitor for `fix`: no line datum over `T = ℝ v₀` in `1 + σ` has the line `σ`. -/
theorem not_lineData_signLine : ¬ ∃ L : LineData trivLine regLevel, L.V = signLine :=
  fun ⟨L, hL⟩ => signLine_not_fix fun g v hv => L.fix g v (by rw [hL]; exact hv)

/-- The homeomorphism `S¹ × (S¹)¹ ≅ (S¹)²`, `κ(s, y) = (s, y₀)`, the `κ` of the module's
`consFin 1`: `A = (S¹)¹` with `C₂` acting by the sign (so `A/B = S^σ`) and its basepoint `∞`
collapsed, `A' = (S¹)²` with `C₂` acting by the sign on the last coordinate and its fat wedge
collapsed; `{∞} × A ∪ S¹ × B` goes onto `B'`. The model is ours; the nearest statement in the
source is the homeomorphism of Schwede, *Global homotopy theory*, p. 233. The map `κ` only
re-brackets cube coordinates and does not appear there. -/
def circleConsData : ConsData {y : Fin 1 → OnePoint ℝ | ∃ j, y j = ∞} (signCube 1)
    {y : Fin 2 → OnePoint ℝ | ∃ j, y j = ∞} signTail where
  κ := consHomeo
  mem_iff s y := by
    change (∃ j, Fin.cons (α := fun _ => OnePoint ℝ) s y j = ∞) ↔ _
    simp only [Nat.reduceAdd, Fin.exists_fin_succ, Fin.isValue, Fin.cons_zero, Fin.cons_succ,
      IsEmpty.exists_iff, or_false, Set.mem_ofPred_eq]
  act g s y := by
    change Fin.cons (α := fun _ => OnePoint ℝ) s (signCube 1 g y) =
      Fin.cons (α := fun _ => OnePoint ℝ) (Fin.cons (α := fun _ => OnePoint ℝ) s y 0)
        (signCube 1 g (Fin.tail (Fin.cons (α := fun _ => OnePoint ℝ) s y)))
    rw [Fin.cons_zero, Fin.tail_cons]

/-- Value row: `κ` carries `-1` on `S^σ` to `signTail (-1)`: at finite points,
`signTail (-1) (κ (t, s)) = κ (t, -s)`. -/
theorem circleConsData_signTail (t s : ℝ) :
    signTail (-1) (circleConsData.κ (.some t, fun _ => .some s)) =
      circleConsData.κ (.some t, fun _ => .some (-s)) :=
  (circleConsData.act (-1) (.some t) (fun _ => .some s)).symm.trans
    (congrArg (fun y => circleConsData.κ (.some t, y)) (signCube_neg_one 1 s))

/-- Competitor for `mem_iff`: with nothing of `A` collapsed (`B = ∅` in place of `{∞}`), `κ`
does not match the collapsed subsets. -/
theorem circleConsData_not_mem_iff_empty : ¬ ∀ s y,
    circleConsData.κ (s, y) ∈ {y : Fin 2 → OnePoint ℝ | ∃ j, y j = ∞} ↔
      s = ∞ ∨ y ∈ (∅ : Set (Fin 1 → OnePoint ℝ)) := by
  intro h
  have e := (h (.some 0) fun _ => ∞).1 ⟨1, rfl⟩
  rcases e with e | e
  · exact OnePoint.coe_ne_infty _ e
  · exact e

/-- Competitor for `act`: with `C₂` acting by the sign on both coordinates of `(S¹)²`
(`signCube 2` in place of `signTail`), `κ` is not equivariant. -/
theorem circleConsData_not_act_signCube : ¬ ∀ g s y,
    circleConsData.κ (s, signCube 1 g y) = signCube 2 g (circleConsData.κ (s, y)) := by
  intro h
  have e := OnePoint.coe_injective (congrFun (h (-1) (.some 1) fun _ => ∞) 0)
  change (1 : ℝ) = (((-1 : ℤˣ) : ℤ) : ℝ) * 1 at e
  rw [negOne_val] at e
  norm_num at e

/-- Competitor for `act`: no `ConsData` for the sign on both coordinates of `(S¹)²` (`signCube 2`)
has the homeomorphism `κ` of `circleConsData`. -/
theorem not_consData_signCube : ¬ ∃ k : ConsData {y : Fin 1 → OnePoint ℝ | ∃ j, y j = ∞}
    (signCube 1) {y : Fin 2 → OnePoint ℝ | ∃ j, y j = ∞} (signCube 2), k.κ = consHomeo :=
  fun ⟨k, hk⟩ => circleConsData_not_act_signCube fun g s y => by
    have e := k.act g s y
    rw [hk] at e
    exact e

/-- Competitor for `act`: with `C₂` acting trivially on `(S¹)²` (in place of `signTail`), `κ` is
not equivariant; this tells `circleConsData` from the module's `consFin 1` (same `κ`, trivial
actions). -/
theorem circleConsData_not_act_trivial :
    ¬ ∀ g s y, circleConsData.κ (s, signCube 1 g y) = circleConsData.κ (s, y) := by
  intro h
  have e := congrFun (h (-1) ∞ fun _ => .some 1) (Fin.succ (0 : Fin 1))
  change Fin.cons (α := fun _ => OnePoint ℝ) ∞ (signCube 1 (-1) fun _ => .some 1)
    (Fin.succ (0 : Fin 1)) = Fin.cons (α := fun _ => OnePoint ℝ) ∞ (fun _ => .some 1)
      (Fin.succ (0 : Fin 1)) at e
  rw [Fin.cons_succ, Fin.cons_succ, signCube_neg_one] at e
  have e' := OnePoint.coe_injective e
  norm_num at e'

end Models

section Adjoint

variable {G : Type w₁} [Group G] [TopologicalSpace G] [DiscreteTopology G] {U : Type u₁}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U} {d : ℕ}

/-- The finite points of the cube of circles. -/
def cubeCoe (x : Fin d → ℝ) : Fin d → OnePoint ℝ := fun i => .some (x i)

/-- The finite points form an open subspace homeomorphic to `ℝ^d`. -/
theorem isOpenEmbedding_cubeCoe : IsOpenEmbedding (cubeCoe (d := d)) := by
  refine ⟨IsEmbedding.piMap fun _ => OnePoint.isOpenEmbedding_coe.isEmbedding, ?_⟩
  rw [show Set.range (cubeCoe (d := d)) = Set.pi Set.univ fun _ => Set.range OnePoint.some from
    Set.range_piMap _]
  exact isOpen_set_pi Set.finite_univ fun _ _ => OnePoint.isOpenEmbedding_coe.isOpen_range

/-- A point of the cube of circles is finite or has a coordinate at infinity. -/
theorem cubeCoe_cases (y : Fin d → OnePoint ℝ) : (∃ x, y = cubeCoe x) ∨ ∃ i, y i = ∞ := by
  by_cases h : ∃ i, y i = ∞
  · exact .inr h
  · push Not at h
    choose x hx using fun i => OnePoint.ne_infty_iff_exists.1 (h i)
    exact .inl ⟨x, funext fun i => (hx i).symm⟩

variable {T : 𝒰.indexingSet}

open Classical in
/-- `(S¹)^d → S^T` of linear coordinates on `T`: a finite point goes to the vector with these
coordinates, the rest to infinity. -/
def cubeSphere (b : (Fin d → ℝ) ≃L[ℝ] ↥T.1) : C(Fin d → OnePoint ℝ, OnePoint ↥T.1) :=
  ⟨fun y => ((isOpenEmbedding_cubeCoe.isEmbedding.toHomeomorph).symm.trans
      b.toHomeomorph).onePointCongr (collapse (Set.range (cubeCoe (d := d))) y),
    (Homeomorph.continuous _).comp (continuous_collapse isOpenEmbedding_cubeCoe.isOpen_range)⟩

omit [DiscreteTopology G] in
/-- `cubeSphere` at a finite point. -/
theorem cubeSphere_coe (b : (Fin d → ℝ) ≃L[ℝ] ↥T.1) (x : Fin d → ℝ) :
    cubeSphere b (cubeCoe x) = .some (b x) := by
  simp only [cubeSphere, ContinuousMap.coe_mk, collapse, dif_pos (Set.mem_range_self x)]
  exact congrArg OnePoint.some (congrArg b
    (isOpenEmbedding_cubeCoe.isEmbedding.toHomeomorph.symm_apply_apply x))

omit [DiscreteTopology G] in
/-- `cubeSphere` sends a point with a coordinate at infinity to infinity. -/
theorem cubeSphere_infty (b : (Fin d → ℝ) ≃L[ℝ] ↥T.1) {y : Fin d → OnePoint ℝ}
    (h : ∃ i, y i = ∞) : cubeSphere b y = ∞ := by
  have : y ∉ Set.range (cubeCoe (d := d)) := by
    rintro ⟨x, rfl⟩
    exact h.elim fun i hi => OnePoint.coe_ne_infty _ hi
  simp only [cubeSphere, ContinuousMap.coe_mk, collapse, dif_neg this]
  rfl

variable (hT : ∀ g, ∀ t ∈ T.1, 𝒰.act g t = t)

include hT in
/-- `G` fixes `S^T` for a fixed `T`. -/
theorem sphere_act_fixed (g : G) (z : OnePoint ↥T.1) :
    (sphereGPrespectrum 𝒰).act T g z = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe t => exact congrArg OnePoint.some (Subtype.ext (hT g t t.2))

/-- The representative `S^d → S^T` of coordinates on a fixed `T`, in degree `d - dim T = 0`. -/
def frameRep (b : (Fin d → ℝ) ≃L[ℝ] ↥T.1) :
    (sphereGPrespectrum 𝒰).SRep ⊤ T d T where
  le := le_rfl
  toFun := ((sphereGPrespectrum 𝒰).structureMap T T le_rfl).comp
    ⟨fun x => (cubeSphere b x.2, x.1),
      ((cubeSphere b).continuous.comp continuous_snd).prodMk continuous_fst⟩
  map_infty y := (sphereGPrespectrum 𝒰).structureMap_infty _ _ _ _
  map_base p y hy := by
    show (sphereGPrespectrum 𝒰).structureMap T T le_rfl (cubeSphere b y, p) = _
    rw [cubeSphere_infty b hy]
    exact (sphereGPrespectrum 𝒰).structureMap_base _ _ _ _
  map_act g _ p q y hq :=
    (congrArg (fun z => (sphereGPrespectrum 𝒰).structureMap T T le_rfl (z, .some q))
      (sphere_act_fixed hT g (cubeSphere b y))).symm.trans
        ((sphereGPrespectrum 𝒰).structureMap_act T T le_rfl g (cubeSphere b y) p q hq)

/-- The stabilisation of `frameRep b` at finite points: `(p, x) ↦ b x + p`. -/
theorem frameRep_stab_coe (b : (Fin d → ℝ) ≃L[ℝ] ↥T.1) {W : 𝒰.indexingSet} (h : T.1 ≤ W.1)
    (p : ↥(W.1 ⊓ T.1ᗮ)) (x : Fin d → ℝ) :
    ((frameRep hT b).stab h).toFun (.some p, cubeCoe x) =
      .some ⟨(b x : U) + p, W.1.add_mem (h (b x).2) p.2.1⟩ := by
  rw [StableRep.stab_apply h _ p 0 p (zero_add _).symm]
  show (sphereGPrespectrum 𝒰).structureMap T W h
    ((sphereGPrespectrum 𝒰).structureMap T T le_rfl (cubeSphere b (cubeCoe x), .some 0),
      .some p) = _
  rw [cubeSphere_coe]
  exact congrArg OnePoint.some (Subtype.ext
    (by show (b x : U) + (0 : U) + p = b x + p; rw [add_zero]))

/-- Coordinates that differ by the reflection in a hyperplane give different classes in the zero
degree homotopy group of the sphere prespectrum: the degree of a reflection is `-1`. -/
theorem frameRep_cls_ne (b b' : (Fin d → ℝ) ≃L[ℝ] ↥T.1) {v : U} (hvT : v ∈ T.1) (hv : v ≠ 0)
    (hb' : ∀ x, (b' x : U) = (ℝ ∙ v)ᗮ.reflection (b x)) :
    ((frameRep hT b).cls : (sphereGPrespectrum 𝒰).homotopyGroup ⊤ T d) ≠
      (frameRep hT b').cls := by
  intro e
  obtain ⟨W, h, h', hh⟩ := (StableClasses.cls_eq_cls_iff _ _).1 e
  obtain ⟨F, h0, h1, hi, hb, -⟩ := hh
  have := W.2.1
  have := T.2.1
  set g := (frameRep hT b).stab h with hg
  set g' := (frameRep hT b').stab h' with hg'
  let r : OnePoint ↥W.1 ≃ₜ OnePoint ↥W.1 :=
    (ℝ ∙ (⟨v, h hvT⟩ : ↥W.1))ᗮ.reflection.toHomeomorph.onePointCongr
  have hwedge : ∀ z : OnePoint ↥(W.1 ⊓ T.1ᗮ) × (Fin d → OnePoint ℝ),
      (∃ p x, z = (.some p, cubeCoe x)) ∨ (z.1 = ∞ ∨ ∃ i, z.2 i = ∞) := by
    rintro ⟨p, y⟩
    induction p using OnePoint.rec with
    | infty => exact .inr (.inl rfl)
    | coe p =>
      rcases cubeCoe_cases y with ⟨x, rfl⟩ | hy
      · exact .inl ⟨p, x, rfl⟩
      · exact .inr (.inr hy)
  have hbase : ∀ (k : (sphereGPrespectrum 𝒰).SRep ⊤ T d W)
      (z : OnePoint ↥(W.1 ⊓ T.1ᗮ) × (Fin d → OnePoint ℝ)),
      (z.1 = ∞ ∨ ∃ i, z.2 i = ∞) → k.toFun z = (∞ : OnePoint ↥W.1) := by
    rintro k ⟨p, y⟩ (hz | hz)
    · cases hz; exact k.map_infty y
    · exact k.map_base p y hz
  have hF : ∀ t z, (z.1 = ∞ ∨ ∃ i, z.2 i = ∞) → F (t, z) = (∞ : OnePoint ↥W.1) := by
    rintro t ⟨p, y⟩ (hz | hz)
    · cases hz; exact hi t y
    · exact hb t p y hz
  have hsurj : Function.Surjective g.toFun := fun z => by
    induction z using OnePoint.rec with
    | infty => exact ⟨(∞, fun _ => ∞), g.map_infty _⟩
    | coe w =>
      obtain ⟨x, hx⟩ := b.surjective (T.1.orthogonalProjectionOnto (w : U))
      refine ⟨(.some ⟨(w : U) - b x, W.1.sub_mem w.2 (h (b x).2), ?_⟩, cubeCoe x), ?_⟩
      · rw [hx]; exact T.1.sub_starProjection_mem_orthogonal _
      · rw [hg, frameRep_stab_coe]
        exact congrArg OnePoint.some (Subtype.ext (add_sub_cancel _ _))
  let q : C(I × (OnePoint ↥(W.1 ⊓ T.1ᗮ) × (Fin d → OnePoint ℝ)), I × OnePoint ↥W.1) :=
    (ContinuousMap.id I).prodMap g.toFun
  have hq : IsQuotientMap q := IsQuotientMap.of_surjective_continuous
    (Function.surjective_id.prodMap hsurj) q.continuous
  have hfac : Function.FactorsThrough F q := by
    rintro ⟨t, z⟩ ⟨t', z'⟩ hzz
    obtain ⟨rfl, hz'⟩ := Prod.ext_iff.1 hzz
    change g.toFun z = g.toFun z' at hz'
    rcases hwedge z with ⟨p, x, rfl⟩ | hz <;> rcases hwedge z' with ⟨p', x', rfl⟩ | hz''
    · rw [hg, frameRep_stab_coe, frameRep_stab_coe] at hz'
      have hsum : (b x : U) + p = b x' + p' := congrArg Subtype.val (OnePoint.coe_injective hz')
      have hd : (b x : U) - b x' = (p' : U) - p := by
        rw [sub_eq_sub_iff_add_eq_add, hsum, add_comm]
      have h0' : (b x : U) - b x' = 0 := by
        refine Submodule.disjoint_def.1 T.1.orthogonal_disjoint _
          (T.1.sub_mem (b x).2 (b x').2) ?_
        rw [hd]; exact T.1ᗮ.sub_mem p'.2.2 p.2.2
      obtain rfl : x = x' := b.injective (Subtype.ext (sub_eq_zero.1 h0'))
      obtain rfl : p = p' := Subtype.ext (add_left_cancel hsum)
      rfl
    · rw [hbase g _ hz'', hg, frameRep_stab_coe] at hz'
      exact absurd hz' (OnePoint.coe_ne_infty _)
    · rw [hbase g _ hz, hg, frameRep_stab_coe] at hz'
      exact absurd hz'.symm (OnePoint.coe_ne_infty _)
    · exact (hF t z hz).trans (hF t z' hz'').symm
  let F' : C(I × OnePoint ↥W.1, OnePoint ↥W.1) := hq.lift F hfac
  have hF' : ∀ t z, F' (t, g.toFun z) = F (t, z) := fun t z =>
    DFunLike.congr_fun (hq.lift_comp F hfac) (t, z)
  have hr : ∀ z, F (1, z) = r (g.toFun z) := fun z => by
    rcases hwedge z with ⟨p, x, rfl⟩ | hz
    · rw [h1, hg, hg', frameRep_stab_coe, frameRep_stab_coe]
      refine congrArg OnePoint.some (Subtype.ext ?_)
      show (b' x : U) + p = ((ℝ ∙ (⟨v, h hvT⟩ : ↥W.1))ᗮ.reflection
        ⟨(b x : U) + p, W.1.add_mem (h (b x).2) p.2.1⟩ : U)
      rw [hb', Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
        Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
      simp only [Submodule.coe_neg, Submodule.coe_sub, Submodule.coe_inner, Submodule.coe_norm,
        inner_add_right, Submodule.inner_right_of_mem_orthogonal hvT p.2.2, add_zero]
      push_cast
      module
    · rw [hF 1 z hz, hbase g z hz]
      rfl
  refine SphereDegree.not_homotopic_id_onePoint_reflection
    (v := (⟨v, h hvT⟩ : ↥W.1)) (fun e0 => hv (congrArg Subtype.val e0))
    ⟨{ toContinuousMap := F', map_zero_left := fun z => ?_, map_one_left := fun z => ?_ }⟩
  · obtain ⟨x, rfl⟩ := hsurj z
    exact (hF' 0 x).trans (h0 x)
  · obtain ⟨x, rfl⟩ := hsurj z
    exact (hF' 1 x).trans (hr x)

/-- A fixed plane of a universe with an orthonormal pair of coordinates `b`, the
coordinates `b₁` with the last one negated and `b₂` with the two exchanged: each differs from `b`
by a reflection of the plane. -/
theorem exists_reflected_frames : ∃ (T : 𝒰.indexingSet)
    (hT : ∀ g, ∀ t ∈ T.1, 𝒰.act g t = t)
    (b b₁ b₂ : (Fin 2 → ℝ) ≃L[ℝ] ↥T.1),
    (∀ x, b₁ x = b (Function.update x 1 (-x 1))) ∧ (∀ x, b₂ x = b (x ∘ Equiv.swap 0 1)) ∧
      ((frameRep hT b).cls : (sphereGPrespectrum 𝒰).homotopyGroup ⊤ T 2) ≠ (frameRep hT b₁).cls ∧
      ((frameRep hT b).cls : (sphereGPrespectrum 𝒰).homotopyGroup ⊤ T 2) ≠ (frameRep hT b₂).cls := by
  obtain ⟨T, hT, hd⟩ := exists_fixed_index (𝒰 := 𝒰) 2
  have := T.2.1
  let o : OrthonormalBasis (Fin 2) ℝ ↥T.1 :=
    (stdOrthonormalBasis ℝ ↥T.1).reindex (finCongr hd)
  let b : (Fin 2 → ℝ) ≃L[ℝ] ↥T.1 := o.toBasis.equivFun.symm.toContinuousLinearEquiv
  have hb : ∀ x, b x = x 0 • o 0 + x 1 • o 1 := fun x => by
    show o.toBasis.equivFun.symm x = _
    rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two]
    rfl
  let neg₁ : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearEquiv.piCongrRight (![LinearEquiv.refl ℝ ℝ, LinearEquiv.neg ℝ] : Fin 2 → ℝ ≃ₗ[ℝ] ℝ)
  let sw : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ (Equiv.swap 0 1)
  let b₁ := neg₁.toContinuousLinearEquiv.trans b
  let b₂ := sw.toContinuousLinearEquiv.trans b
  have h₁ : ∀ x, b₁ x = b (Function.update x 1 (-x 1)) := fun x => by
    refine congrArg b (funext fun i => ?_)
    fin_cases i <;> simp [neg₁]
  have h₂ : ∀ x, b₂ x = b (x ∘ Equiv.swap 0 1) := fun x => rfl
  have hi : ∀ i j, inner ℝ (o i : U) (o j) =
      if i = j then (1 : ℝ) else 0 := fun i j => by
    rw [← Submodule.coe_inner]; exact orthonormal_iff_ite.1 o.orthonormal i j
  refine ⟨T, hT, b, b₁, b₂, h₁, h₂, frameRep_cls_ne hT b b₁ (v := (o 1 : _)) (o 1).2 ?_ ?_,
    frameRep_cls_ne hT b b₂ (v := (o 0 : _) - o 1) (T.1.sub_mem (o 0).2 (o 1).2) ?_ ?_⟩
  · exact fun e => by simpa [e] using hi 1 1
  · intro x
    rw [h₁, hb, hb, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    have hn : ‖(o 1 : U)‖ = 1 := o.orthonormal.1 1
    simp [hn, inner_add_right, inner_smul_right, hi]
    module
  · intro e
    have := congrArg (inner ℝ (o 0 : U)) e
    simp only [inner_sub_right, hi, inner_zero_right] at this
    norm_num at this
  · intro x
    rw [h₂, hb, hb, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    have hn : ‖(o 0 : U) - o 1‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, hi]
      norm_num
    have hu : ∀ i, ‖(o i : U)‖ = 1 := o.orthonormal.1
    simp [hn, hu, inner_add_right, inner_sub_left, inner_smul_right, hi]
    module

/-- The loop isomorphism reads the loop coordinate last and forwards: on a fixed plane of the
sphere prespectrum it sends the class of a loop representative to the class of its adjoint `g`,
which is neither the class of `g` with the loop coordinate reversed nor of `g` with the loop
coordinate first. -/
theorem exists_adjoint_frames :
    ∃ (T : 𝒰.indexingSet) (f : (sphereGPrespectrum 𝒰).loop.SRep ⊤ T 1 T)
      (g g₁ g₂ : (sphereGPrespectrum 𝒰).SRep ⊤ T 2 T),
      (∀ p y s, g.toFun (p, Fin.snoc y s) = ((loopEval (sphereGPrespectrum 𝒰)).map T (f.toFun (p, y), s))) ∧
      (∀ p y, g₁.toFun (p, y) =
        g.toFun (p, Function.update y 1 (OnePoint.map Neg.neg (y 1)))) ∧
      (∀ p y, g₂.toFun (p, y) = g.toFun (p, y ∘ Equiv.swap 0 1)) ∧
      (g.cls : (sphereGPrespectrum 𝒰).homotopyGroup ⊤ T 2) ≠ g₁.cls ∧ (g.cls : (sphereGPrespectrum 𝒰).homotopyGroup ⊤ T 2) ≠ g₂.cls ∧
      loopMap (sphereGPrespectrum 𝒰) ⊤ T 1 f.cls = g.cls := by
  obtain ⟨T, hT, b, b₁, b₂, h₁, h₂, n₁, n₂⟩ := exists_reflected_frames (𝒰 := 𝒰)
  have hadj : ∀ p y s, (frameRep hT b).toFun (p, Fin.snoc y s) = (loopEval (sphereGPrespectrum 𝒰)).map T
      ((unloopRep (loopEval_isLoop (sphereGPrespectrum 𝒰)) (frameRep hT b)).toFun (p, y), s) :=
    fun p y s => (Pairing.map_unloop (loopEval_isLoop (sphereGPrespectrum 𝒰)) (splitLast (frameRep hT b))
      (splitLast_infty _) (p, y) s).symm
  have key : ∀ (b' : (Fin 2 → ℝ) ≃L[ℝ] ↥T.1) (τ : (Fin 2 → OnePoint ℝ) → Fin 2 → OnePoint ℝ),
      (∀ x, ∃ x', τ (cubeCoe x) = cubeCoe x' ∧ b' x = b x') →
      (∀ y, (∃ i, y i = ∞) → ∃ i, τ y i = ∞) →
      ∀ p y, (frameRep hT b').toFun (p, y) = (frameRep hT b).toFun (p, τ y) := by
    intro b' τ hf hi p y
    refine congrArg (fun z => (sphereGPrespectrum 𝒰).structureMap T T le_rfl (z, p)) ?_
    rcases cubeCoe_cases y with ⟨x, rfl⟩ | hy
    · obtain ⟨x', hx', hxb⟩ := hf x
      rw [hx', cubeSphere_coe, cubeSphere_coe, hxb]
    · rw [cubeSphere_infty b' hy, cubeSphere_infty b (hi y hy)]
  refine ⟨T, _, frameRep hT b, frameRep hT b₁,
    frameRep hT b₂, hadj, key b₁ _ (fun x => ⟨_, ?_, h₁ x⟩) ?_,
    key b₂ (fun y => y ∘ Equiv.swap 0 1) (fun x => ⟨_, rfl, h₂ x⟩) ?_, n₁, n₂,
    loopMap_cls _ _ hadj⟩
  · funext i
    fin_cases i <;> simp [cubeCoe]
  · rintro y ⟨i, hi⟩
    by_cases h : i = 1
    · subst h; exact ⟨1, by simp [hi]⟩
    · exact ⟨i, by simp [Function.update_of_ne h, hi]⟩
  · rintro y ⟨i, hi⟩
    exact ⟨Equiv.swap 0 1 i, by simp [hi]⟩

/-- The suspension adds the circle coordinate last and forwards: on the loops of the sphere
prespectrum of a fixed plane the class of `f ∧ S¹` differs from the classes of the two reflected
representatives, and the suspension gives the first. -/
theorem exists_suspension_frames :
    ∃ (T : 𝒰.indexingSet) (f : (sphereGPrespectrum 𝒰).loop.SRep ⊤ T 1 T)
      (g g₁ g₂ : (sphereGPrespectrum 𝒰).loop.suspension.SRep ⊤ T 2 T),
      (∀ p y s, g.toFun (p, Fin.snoc y s) = (suspPair (sphereGPrespectrum 𝒰).loop).map T (f.toFun (p, y), s)) ∧
      (∀ p y, g₁.toFun (p, y) =
        g.toFun (p, Function.update y 1 (OnePoint.map Neg.neg (y 1)))) ∧
      (∀ p y, g₂.toFun (p, y) = g.toFun (p, y ∘ Equiv.swap 0 1)) ∧
      (g.cls : (sphereGPrespectrum 𝒰).loop.suspension.homotopyGroup ⊤ T 2) ≠ g₁.cls ∧
      (g.cls : (sphereGPrespectrum 𝒰).loop.suspension.homotopyGroup ⊤ T 2) ≠ g₂.cls ∧
      suspensionMap (sphereGPrespectrum 𝒰).loop ⊤ T 1 f.cls = g.cls := by
  obtain ⟨T, f, g, g₁, g₂, hadj, h₁, h₂, n₁, n₂, hα⟩ :=
    exists_adjoint_frames (𝒰 := 𝒰)
  let h := (suspPair (sphereGPrespectrum 𝒰).loop).suspRep (Fin.last 1) f
  let flip : C(Fin 2 → OnePoint ℝ, Fin 2 → OnePoint ℝ) :=
    ⟨fun y => Function.update y 1 (OnePoint.map Neg.neg (y 1)), continuous_id.update _
      ((Homeomorph.neg ℝ).onePointCongr.continuous.comp (continuous_apply _))⟩
  let swap : C(Fin 2 → OnePoint ℝ, Fin 2 → OnePoint ℝ) :=
    ⟨fun y => y ∘ Equiv.swap 0 1, continuous_pi fun i => continuous_apply _⟩
  have hflip : ∀ y ∈ {y : Fin 2 → OnePoint ℝ | ∃ i, y i = ∞}, ∃ i, flip y i = ∞ := by
    rintro y ⟨i, hi⟩
    rcases eq_or_ne i 1 with rfl | hne
    · exact ⟨1, by simp [flip, hi]⟩
    · exact ⟨i, by simp [flip, Function.update_of_ne hne, hi]⟩
  have hswap : ∀ y ∈ {y : Fin 2 → OnePoint ℝ | ∃ i, y i = ∞}, ∃ i, swap y i = ∞ := by
    rintro y ⟨i, hi⟩
    exact ⟨Equiv.swap 0 1 i, by simp [swap, hi]⟩
  let k₁ := h.comap (a' := fun _ y => y) flip hflip fun _ _ _ => rfl
  let k₂ := h.comap (a' := fun _ y => y) swap hswap fun _ _ _ => rfl
  have e : ∀ y, g.toFun y = (h.map (suspensionCounit _)).toFun y := fun ⟨p, y⟩ => by
    refine Eq.trans ?_ (rfl : (loopEval _).map T (f.toFun (p, Fin.removeNth (Fin.last 1) y),
      y (Fin.last 1)) = _)
    rw [← hadj, Fin.removeNth_last, Fin.snoc_init_self]
  have hg : (h.map (suspensionCounit _)).cls = g.cls :=
    congrArg StableRep.cls (StableRep.ext (ContinuousMap.ext fun z => (e z).symm))
  have hk₁ : (k₁.map (suspensionCounit _)).cls = g₁.cls :=
    congrArg StableRep.cls (StableRep.ext (ContinuousMap.ext fun ⟨p, y⟩ =>
      ((e (p, flip y)).symm).trans (h₁ p y).symm))
  have hk₂ : (k₂.map (suspensionCounit _)).cls = g₂.cls :=
    congrArg StableRep.cls (StableRep.ext (ContinuousMap.ext fun ⟨p, y⟩ =>
      ((e (p, swap y)).symm).trans (h₂ p y).symm))
  have hsnoc : ∀ p y s, h.toFun (p, Fin.snoc y s) =
      (suspPair (sphereGPrespectrum 𝒰).loop).map T (f.toFun (p, y), s) :=
    fun p y s => by
      show (suspPair _).map T (f.toFun (p, Fin.removeNth (Fin.last 1)
        (Fin.snoc y s : Fin 2 → OnePoint ℝ)), (Fin.snoc y s : Fin 2 → OnePoint ℝ) (Fin.last 1)) = _
      rw [Fin.removeNth_last, Fin.init_snoc, Fin.snoc_last]
  exact ⟨T, f, h, k₁, k₂, hsnoc, fun _ _ => rfl,
    fun _ _ => rfl,
    fun eq => n₁ (hg.symm.trans ((congrArg (StableClasses.map (suspensionCounit _)) eq).trans hk₁)),
    fun eq => n₂ (hg.symm.trans ((congrArg (StableClasses.map (suspensionCounit _)) eq).trans hk₂)),
    suspensionMap_cls _ _ hsnoc⟩

end Adjoint

section Models

/-- The loop isomorphism reads the loop coordinate last and forwards: on a fixed plane of the
sphere prespectrum it sends the class of a loop representative to the class of its adjoint `g`,
which is neither the class of `g` with the loop coordinate reversed nor of `g` with the loop
coordinate first. -/
theorem exists_loopMap_cls_eq_adjoint :
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℝ U) (𝒰 : GUniverse ℤˣ U)
      (X : GPrespectrum.{0, 0, 0} 𝒰) (T : 𝒰.indexingSet) (f : X.loop.SRep ⊤ T 1 T)
      (g g₁ g₂ : X.SRep ⊤ T 2 T),
      (∀ p y s, g.toFun (p, Fin.snoc y s) = ((loopEval X).map T (f.toFun (p, y), s))) ∧
      (∀ p y, g₁.toFun (p, y) =
        g.toFun (p, Function.update y 1 (OnePoint.map Neg.neg (y 1)))) ∧
      (∀ p y, g₂.toFun (p, y) = g.toFun (p, y ∘ Equiv.swap 0 1)) ∧
      (g.cls : X.homotopyGroup ⊤ T 2) ≠ g₁.cls ∧ (g.cls : X.homotopyGroup ⊤ T 2) ≠ g₂.cls ∧
      loopMap X ⊤ T 1 f.cls = g.cls := by
  obtain ⟨T, f, g, g₁, g₂, hs⟩ := exists_adjoint_frames (𝒰 := signRealUniverse)
  exact ⟨WithLp 2 (↥realInfty × ↥realInfty), _, _, signRealUniverse,
    sphereGPrespectrum signRealUniverse, T, f, g, g₁, g₂, hs⟩

/-- The suspension adds the circle coordinate last and forwards: on the loops of the sphere
prespectrum of a fixed plane the class of `f ∧ S¹` differs from the classes of the two reflected
representatives, and the suspension gives the first. -/
theorem exists_suspensionMap_cls_eq :
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℝ U) (𝒰 : GUniverse ℤˣ U)
      (X : GPrespectrum.{0, 0, 0} 𝒰) (T : 𝒰.indexingSet) (f : X.SRep ⊤ T 1 T)
      (g g₁ g₂ : X.suspension.SRep ⊤ T 2 T),
      (∀ p y s, g.toFun (p, Fin.snoc y s) = (suspPair X).map T (f.toFun (p, y), s)) ∧
      (∀ p y, g₁.toFun (p, y) =
        g.toFun (p, Function.update y 1 (OnePoint.map Neg.neg (y 1)))) ∧
      (∀ p y, g₂.toFun (p, y) = g.toFun (p, y ∘ Equiv.swap 0 1)) ∧
      (g.cls : X.suspension.homotopyGroup ⊤ T 2) ≠ g₁.cls ∧
      (g.cls : X.suspension.homotopyGroup ⊤ T 2) ≠ g₂.cls ∧
      suspensionMap X ⊤ T 1 f.cls = g.cls := by
  obtain ⟨T, f, g, g₁, g₂, hs⟩ := exists_suspension_frames (𝒰 := signRealUniverse)
  exact ⟨WithLp 2 (↥realInfty × ↥realInfty), _, _, signRealUniverse,
    (sphereGPrespectrum signRealUniverse).loop, T, f, g, g₁, g₂, hs⟩

end Models

section Joined

variable {G : Type w} [Group G] [TopologicalSpace G] [DiscreteTopology G] {U : Type u}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

/-- A fixed line `T' = ℝ v₀` with its coordinate `b : s ↦ s v₀` and the coordinate `b₁ : s ↦ -s v₀`,
whose classes differ. -/
theorem exists_line_frames :
    ∃ (T' : 𝒰.indexingSet) (hT : ∀ g, ∀ t ∈ T'.1, 𝒰.act g t = t)
      (L : LineData (botIndex (𝒰 := 𝒰)) T') (b b₁ : (Fin 1 → ℝ) ≃L[ℝ] ↥T'.1),
      (∀ r : ↥L.V.1, (b fun _ => L.e r : U) = r) ∧
      (∀ p y, (frameRep hT b₁).toFun (p, y) = (frameRep hT b).toFun (p, fun _ => circleNeg (y 0))) ∧
      ((frameRep hT b).cls : (sphereGPrespectrum 𝒰).homotopyGroup ⊤ T' 1) ≠
        (frameRep hT b₁).cls := by
  obtain ⟨T', hT, hd⟩ := exists_fixed_index (𝒰 := 𝒰) 1
  have := T'.2.1
  let b : (Fin 1 → ℝ) ≃L[ℝ] ↥T'.1 :=
    ((Module.finBasisOfFinrankEq ℝ ↥T'.1 hd).equivFun.symm).toContinuousLinearEquiv
  let b₁ : (Fin 1 → ℝ) ≃L[ℝ] ↥T'.1 := (ContinuousLinearEquiv.neg ℝ).trans b
  refine ⟨T', hT, { V := T'
                    hT := (bot_sup_eq T'.1).symm
                    hTV := Submodule.isOrtho_bot_left
                    e := b.symm.toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
                    fix := hT }, b, b₁, fun r => ?_, fun p y => ?_, ?_⟩
  · have h : (fun _ => b.symm r 0 : Fin 1 → ℝ) = b.symm r :=
      funext fun i => by rw [Fin.fin_one_eq_zero i]
    exact congrArg Subtype.val ((congrArg b h).trans (b.apply_symm_apply r))
  · refine congrArg (fun z => (sphereGPrespectrum 𝒰).structureMap T' T' le_rfl (z, p)) ?_
    rcases cubeCoe_cases y with ⟨x, rfl⟩ | hy
    · have hx : (fun _ => circleNeg (cubeCoe x 0) : Fin 1 → OnePoint ℝ) =
          cubeCoe (-x) := funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl
      rw [hx, cubeSphere_coe, cubeSphere_coe]
      rfl
    · have hy' : ∃ i : Fin 1, (fun _ => circleNeg (y 0) : Fin 1 → OnePoint ℝ) i = ∞ := by
        obtain ⟨i, hi⟩ := hy
        rw [Fin.fin_one_eq_zero i] at hi
        exact ⟨0, by show circleNeg (y 0) = ∞; rw [hi]; rfl⟩
      rw [cubeSphere_infty b₁ hy, cubeSphere_infty b hy']
  · have hv : ∀ x, b x = x 0 • b 1 := fun x => by
      rw [← _root_.map_smul]
      exact congrArg b (funext fun i => by rw [Fin.fin_one_eq_zero i]; simp)
    have h1 : b 1 ≠ 0 := fun e => one_ne_zero (b.map_eq_zero_iff.1 e)
    refine frameRep_cls_ne hT b b₁ (v := (b 1 : _)) (b 1).2 (fun e => h1 (Subtype.ext e))
      fun x => ?_
    have e : (b₁ x : U) = -b x := by
      show ((b (-x) : ↥T'.1) : U) = -b x
      rw [map_neg]; rfl
    rw [e, hv x, Submodule.coe_smul, _root_.map_smul, Submodule.reflection_orthogonal_apply,
      Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _), smul_neg]

/-- Over a fixed line `T' = ℝ v₀` the class of `s ↦ s v₀` is joined to the class of the identity of
`S^{T'}`, and it differs from the class of `s ↦ -s v₀`. -/
theorem exists_joined_frames :
    ∃ (T T' : 𝒰.indexingSet) (L : LineData T T')
      (f : (sphereGPrespectrum 𝒰).SRep ⊤ T 0 T') (g g₁ : (sphereGPrespectrum 𝒰).SRep ⊤ T' 1 T'),
      (∀ (p : ↥(T'.1 ⊓ T.1ᗮ)) (q : ↥(T'.1 ⊓ T'.1ᗮ)) (r : ↥L.V.1) y, (p : U) = q + r →
        f.toFun (.some p, y) = g.toFun (.some q, fun _ => .some (L.e r))) ∧
      (∀ p y, g₁.toFun (p, y) = g.toFun (p, fun _ => OnePoint.map Neg.neg (y 0))) ∧
      (g.cls : (sphereGPrespectrum 𝒰).homotopyGroup ⊤ T' 1) ≠ g₁.cls ∧
      StableClasses.lineJoin L (consFin 0) g.cls = f.cls := by
  obtain ⟨T', hT, L, b, b₁, -, hb₁, hne⟩ := exists_line_frames (𝒰 := 𝒰)
  refine ⟨botIndex, T', L, (frameRep hT b).lineJoin L (consFin 0), frameRep hT b, frameRep hT b₁,
    fun p q r y hp => ?_, hb₁, hne, rfl⟩
  refine (StableRep.lineJoin_coe L (consFin 0) (frameRep hT b) q r y p hp).trans ?_
  exact congrArg (fun c => (frameRep hT b).toFun (.some q, c)) (funext fun i => by
    rw [Fin.fin_one_eq_zero i]; rfl)

/-- In `π_0` of the sphere prespectrum the class of the identity of the sphere of a fixed line has
the class of `v ↦ -v` as its inverse, and the two differ. -/
theorem exists_neg_cls_id :
    ∃ (T' : 𝒰.indexingSet) (f f₁ : (sphereGPrespectrum 𝒰).SRep ⊤ botIndex 0 T'),
      (∀ p y, f.toFun (.some p, y) = .some ⟨p, p.2.1⟩) ∧
      (∀ p y, f₁.toFun (.some p, y) = .some ⟨-p, T'.1.neg_mem p.2.1⟩) ∧
      -(f.cls : (sphereGPrespectrum 𝒰).homotopyGroup ⊤ botIndex 0) = f₁.cls ∧
      (f.cls : (sphereGPrespectrum 𝒰).homotopyGroup ⊤ botIndex 0) ≠ f₁.cls := by
  obtain ⟨T', hT, L, b, b₁, hb, hb₁, hne⟩ := exists_line_frames (𝒰 := 𝒰)
  let J : (sphereGPrespectrum 𝒰).homotopyGroup ⊤ T' 1 →+
      (sphereGPrespectrum 𝒰).homotopyGroup ⊤ botIndex 0 :=
    AddMonoidHom.mk' (StableClasses.lineJoin L (consFin 0))
      (StableClasses.lineJoin_consFin_zero_add L)
  have hneg : -((frameRep hT b).cls : (sphereGPrespectrum 𝒰).homotopyGroup ⊤ T' 1) =
      (frameRep hT b₁).cls := neg_cls_eq (frameRep hT b) (frameRep hT b₁) fun p y => by
    rw [hb₁]
    refine congrArg (fun c => (frameRep hT b).toFun (p, c)) (funext fun i => ?_)
    rw [Fin.fin_one_eq_zero i, show (Fin.last 0) = 0 from rfl, Function.update_self]
  have hV : ∀ p : ↥(T'.1 ⊓ (botIndex (𝒰 := 𝒰)).1ᗮ), (p : U) ∈ L.V.1 := fun p =>
    (L.hT.trans (bot_sup_eq L.V.1)) ▸ p.2.1
  have key : ∀ (p : ↥(T'.1 ⊓ (botIndex (𝒰 := 𝒰)).1ᗮ)) (x : Fin 1 → ℝ) (z : ↥T'.1), (b x : U) = z →
      (frameRep hT b).toFun (.some 0, cubeCoe x) = .some z := fun p x z hz => by
    rw [← StableRep.stab_self (frameRep hT b), frameRep_stab_coe hT b le_rfl 0 x]
    exact congrArg OnePoint.some (Subtype.ext ((add_zero _).trans hz))
  refine ⟨T', (frameRep hT b).lineJoin L (consFin 0), (frameRep hT b₁).lineJoin L (consFin 0),
    fun p y => ?_, fun p y => ?_, (map_neg J (frameRep hT b).cls).symm.trans (congrArg J hneg),
    fun e => hne ((lineEquiv L (consFin 0)).injective e)⟩
  · rw [StableRep.lineJoin_coe L (consFin 0) (frameRep hT b) 0 ⟨p, hV p⟩ y p (zero_add _).symm]
    refine Eq.trans (congrArg (fun c => (frameRep hT b).toFun (.some 0, c)) (funext fun i => ?_))
      (key p (fun _ => L.e ⟨p, hV p⟩) _ (hb ⟨p, hV p⟩))
    rw [Fin.fin_one_eq_zero i]; rfl
  · rw [StableRep.lineJoin_coe L (consFin 0) (frameRep hT b₁) 0 ⟨p, hV p⟩ y p (zero_add _).symm,
      hb₁]
    refine Eq.trans (congrArg (fun c => (frameRep hT b).toFun (.some 0, c)) (funext fun i => ?_))
      (key p (-fun _ => L.e ⟨p, hV p⟩) _ ?_)
    · rw [Fin.fin_one_eq_zero i]; rfl
    · rw [map_neg]
      exact congrArg Neg.neg (hb ⟨p, hV p⟩)

end Joined

section Models

/-- The loop of a representative runs forwards once through the circle coordinate: for `f ∧ S¹` over
the sphere prespectrum it passes the points `-1` and `1` at the times `1/4` and `3/4`, where its
values differ. -/
theorem exists_loopOf_forward :
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℝ U) (𝒰 : GUniverse ℤˣ U)
      (X : GPrespectrum.{0, 0, 0} 𝒰) (T W : 𝒰.indexingSet)
      (φ : C(OnePoint ↥(W.1 ⊓ T.1ᗮ) × ((Fin 1 → OnePoint ℝ) × OnePoint ℝ), X.space W))
      (hφ : ∀ p c y, c 0 = ∞ → φ (p, (c, y)) = X.base W) (p : OnePoint ↥(W.1 ⊓ T.1ᗮ))
      (c : Fin 1 → OnePoint ℝ) (y : OnePoint ℝ),
      loopOf 0 φ hφ (p, (c, y)) ⟨1 / 4, by norm_num, by norm_num⟩ =
          φ (p, (fun _ => .some (-1), y)) ∧
        loopOf 0 φ hφ (p, (c, y)) ⟨3 / 4, by norm_num, by norm_num⟩ =
          φ (p, (fun _ => .some 1, y)) ∧
        φ (p, (fun _ => .some (-1), y)) ≠ φ (p, (fun _ => .some 1, y)) := by
  have h₁ : circleQuot ⟨1 / 4, by norm_num, by norm_num⟩ = .some (-1) := by
    rw [circleQuot_of_mem _ (by norm_num)]
    norm_num [abs_of_neg]
  have h₃ : circleQuot ⟨3 / 4, by norm_num, by norm_num⟩ = .some 1 := by
    rw [circleQuot_of_mem _ (by norm_num)]
    norm_num
  have e : ∀ (c : Fin 1 → OnePoint ℝ) s, Function.update c 0 s = fun _ => s := fun c s =>
    funext fun i => by rw [Fin.fin_one_eq_zero i, Function.update_self]
  have val : ∀ (t : I) (x : ℝ), circleQuot t = .some x →
      loopOf 0 suspUnitRep.toFun suspUnitRep_cube (.some 0, (fun _ => ∞, .some 0)) t =
        suspUnitRep.toFun (.some 0, (fun _ => .some x, .some 0)) := fun t x ht =>
    congrArg (fun c => suspUnitRep.toFun (.some 0, (c, .some 0)))
      ((congrArg (Function.update (fun _ : Fin 1 => (∞ : OnePoint ℝ)) 0) ht).trans (e _ _))
  refine ⟨_, _, _, _, _, _, _, suspUnitRep.toFun, suspUnitRep_cube, .some 0, fun _ => ∞, .some 0,
    val _ _ h₁, val _ _ h₃, fun h => ?_⟩
  have coe : ∀ x : ℝ, suspUnitRep.toFun (.some 0, (fun _ => .some x, .some 0)) =
      (.some (⟨x • trivVec +
        ((0 : ↥(regLevel.1 ⊓ trivLine.1ᗮ)) : WithLp 2 (↥realInfty × ↥realInfty)),
          mem_regLevel x 0⟩, 0) : OnePoint (↥regLevel.1 × ℝ)) := fun x => rfl
  have h' := (coe (-1)).symm.trans (h.trans (coe 1))
  have := (join_inj (congrArg Subtype.val (congrArg Prod.fst (OnePoint.coe_injective h')))).1
  norm_num at this

/-- Joining the circle coordinate to a fixed line keeps its direction: over the fixed line `T' = ℝ
v₀` the class of `S¹ → S^{T'}`, `s ↦ s v₀`, goes to the class of the identity of `S^{T'}`, and it
differs from the class of `s ↦ -s v₀`. -/
theorem exists_lineJoin_cls_eq :
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℝ U) (𝒰 : GUniverse ℤˣ U)
      (X : GPrespectrum.{0, 0, 0} 𝒰) (T T' : 𝒰.indexingSet) (L : LineData T T')
      (f : X.SRep ⊤ T 0 T') (g g₁ : X.SRep ⊤ T' 1 T'),
      (∀ (p : ↥(T'.1 ⊓ T.1ᗮ)) (q : ↥(T'.1 ⊓ T'.1ᗮ)) (r : ↥L.V.1) y, (p : U) = q + r →
        f.toFun (.some p, y) = g.toFun (.some q, fun _ => .some (L.e r))) ∧
      (∀ p y, g₁.toFun (p, y) = g.toFun (p, fun _ => OnePoint.map Neg.neg (y 0))) ∧
      (g.cls : X.homotopyGroup ⊤ T' 1) ≠ g₁.cls ∧
      StableClasses.lineJoin L (consFin 0) g.cls = f.cls := by
  obtain ⟨T, T', L, f, g, g₁, hs⟩ := exists_joined_frames (𝒰 := signRealUniverse)
  exact ⟨WithLp 2 (↥realInfty × ↥realInfty), _, _, signRealUniverse,
    sphereGPrespectrum signRealUniverse, T, T', L, f, g, g₁, hs⟩

/-- A vector that differs from its negative has no vanishing nonzero multiple. -/
private theorem smul_ne_zero_of_neg_ne {M : Type*} [AddCommGroup M] [Module ℝ M] {v : M}
    (hv : -v ≠ v) {x : ℝ} (hx : x ≠ 0) : x • v ≠ 0 :=
  smul_ne_zero hx fun h => hv (by rw [h, neg_zero])

/-- A pinch function is continuous in all variables together: the function that is finite over the
point `0` of the sphere alone satisfies the other clauses and is continuous over each point of the
sphere, but it is no pinch function. -/
theorem exists_discontinuous_not_isPinchFun :
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℝ U) (𝒰 : GUniverse ℤˣ U)
      (X : GPrespectrum.{0, 0, 0} 𝒰) (T W : 𝒰.indexingSet)
      (h : OnePoint ↥(W.1 ⊓ T.1ᗮ) × ((Fin 1 → OnePoint ℝ) × Unit) → X.space W),
      (∀ p, Continuous fun z => h (p, z)) ∧
      (∀ p c y s, h (p, (Function.update c 0 s, y)) = h (p, (c, y))) ∧
      (∀ w, h (∞, w) = X.base W) ∧
      (∀ p c y, ((∃ j, j ≠ 0 ∧ c j = ∞) ∨ y ∈ (∅ : Set Unit)) → h (p, (c, y)) = X.base W) ∧
      (∀ g ∈ (⊤ : Subgroup ℤˣ), ∀ (p q : ↥(W.1 ⊓ T.1ᗮ)) c y, (q : U) = 𝒰.act g p →
        h (.some q, (c, y)) = X.act W g (h (.some p, (c, y)))) ∧
      ¬ IsPinchFun X ⊤ T (∅ : Set Unit) (fun _ y => y) (0 : Fin 1) W h := by
  classical
  let pt : OnePoint ↥regLevel.1 := .some 0
  let h : OnePoint ↥(regLevel.1 ⊓ trivLine.1ᗮ) × ((Fin 1 → OnePoint ℝ) × Unit) →
      OnePoint ↥regLevel.1 := fun z => if z.1 = .some 0 then pt else ∞
  have hfix : ∀ g, signSphere.act regLevel g pt = pt := fun g =>
    congrArg OnePoint.some (Subtype.ext (map_zero (signRealUniverse.act g)))
  have hcont : ∀ p, Continuous fun z => h (p, z) := fun p =>
    (continuous_const : Continuous fun _ : (Fin 1 → OnePoint ℝ) × Unit =>
      if p = .some 0 then pt else ∞)
  refine ⟨_, _, _, signRealUniverse, signSphere, trivLine, regLevel, h, hcont, fun p c y s => rfl,
    fun w => if_neg (OnePoint.infty_ne_coe _), ?_, fun g _ p q c y hq => ?_,
    fun hp => ?_⟩
  · rintro p c y (⟨j, hj, -⟩ | hy)
    · exact (hj (Subsingleton.elim _ _)).elim
    · exact hy.elim
  · have hpq : q = 0 ↔ p = 0 := by
      rw [← Submodule.coe_eq_zero, hq, map_eq_zero_iff _ (signRealUniverse.act g).injective,
        Submodule.coe_eq_zero]
    by_cases hp : p = 0
    · have e : ∀ p : ↥(regLevel.1 ⊓ trivLine.1ᗮ), p = 0 → h (.some p, (c, y)) = pt := fun p hp =>
        if_pos (congrArg OnePoint.some hp)
      exact (e q (hpq.2 hp)).trans ((hfix g).symm.trans
        (congrArg (signSphere.act regLevel g) (e p hp).symm))
    · have e : ∀ p : ↥(regLevel.1 ⊓ trivLine.1ᗮ), p ≠ 0 → h (.some p, (c, y)) = ∞ := fun p hp =>
        if_neg fun e => hp (OnePoint.coe_injective e)
      exact (e q (mt hpq.1 hp)).trans ((signSphere.act_base regLevel g).symm.trans
        (congrArg (signSphere.act regLevel g) (e p hp).symm))
  · have hc : Continuous fun x : ℝ => h (.some (x • signPt), (fun _ => ∞, ())) :=
      hp.continuous.comp ((OnePoint.continuous_coe.comp (continuous_id.smul
        continuous_const)).prodMk continuous_const)
    have ho : IsOpen ((fun x : ℝ => h (.some (x • signPt), (fun _ => ∞, ()))) ⁻¹' {∞}ᶜ) :=
      (OnePoint.isClosed_infty.isOpen_compl).preimage hc
    refine not_isOpen_singleton (0 : ℝ) ?_
    convert ho using 1
    ext x
    rw [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro rfl e
      exact OnePoint.coe_ne_infty _
        ((if_pos (congrArg OnePoint.some (zero_smul ℝ signPt)) : h _ = pt).symm.trans e)
    · intro e
      by_contra hx
      exact e (if_neg fun e' =>
        smul_ne_zero_of_neg_ne neg_signPt_ne hx (OnePoint.coe_injective e'))

/-- The projection `X ∧ (C₂)₊ → X` of the sphere prespectrum is a pairing with a based space on
which the group acts by translation: the action on the second factor need not be trivial. -/
theorem exists_pairing_translation :
    ∃ (U : Type) (_ : NormedAddCommGroup U) (_ : InnerProductSpace ℝ U) (𝒰 : GUniverse ℤˣ U)
      (X : GPrespectrum.{0, 0, 0} 𝒰)
      (P : X.Pairing X (Sum.inr () : ℤˣ ⊕ Unit) fun g => Sum.map (g * ·) id),
      ∀ W x g, P.map W (x, Sum.inl g) = x :=
  ⟨_, _, _, signRealUniverse, signSphere,
    { map := fun W => ⟨fun x => x.2.elim (fun _ => x.1) fun _ => signSphere.base W,
        continuous_prod_of_discrete_right.2 fun s => by
          rcases s with s | s
          · exact continuous_id
          · exact continuous_const⟩
      map_base := fun W s => by rcases s with s | s <;> rfl
      map_infty := fun W x => rfl
      map_act := fun W g x s => by
        rcases s with s | s
        · rfl
        · exact (signSphere.act_base W g).symm
      map_structureMap := fun V W h x r s => by
        rcases s with s | s
        · rfl
        · exact (signSphere.structureMap_base V W h r).symm },
    fun _ _ _ => rfl⟩

end Models

end HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.HomotopyGroups

end
end
