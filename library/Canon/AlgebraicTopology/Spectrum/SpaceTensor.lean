/-
The tensor and the cotensor of a spectrum by an unpointed space.
-/
import Canon.AlgebraicTopology.Spectrum.SmashProduct
import Canon.AlgebraicTopology.Spectrum.Spectrification
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

/-!
# Tensors and cotensors of spectra by unpointed spaces

For a spectrum `X` and an unpointed space `K`, the cotensor `X^K` has the mapping spaces
`C(K, X V)` as levels, and the tensor `K ⊗ X` is the spectrification of the prespectrum whose
level at `V` is the smash product of `K₊` with `X V`. Both are formed as for compactly generated
spaces: products are k-ified, and a set of maps out of `K` is topologised through the compact
Hausdorff spaces mapping to `K`.

## Main definitions

* `CoordinateFree.Prespectrum.spaceTensor X K`: the prespectrum with levels `K₊ ∧ X V`.
* `CoordinateFree.Spectrum.spaceTensor X K`: its spectrification `K ⊗ X`.
* `CoordinateFree.Spectrum.spaceCotensor X K`: the cotensor `X^K`.
-/

universe u v w

open CategoryTheory OnePoint Topology

noncomputable section

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- The k-ification of a space: the same points, with the topology coinduced by the maps from
compact Hausdorff spaces. -/
def KIfy (P : Type w) : Type w := P

namespace KIfy

variable {P : Type w}

/-- A point, as a point of the k-ification. -/
def of (p : P) : KIfy P := p

/-- A point of the k-ification, as a point. -/
def val (p : KIfy P) : P := p

variable [TopologicalSpace P]

instance : TopologicalSpace (KIfy P) := TopologicalSpace.compactlyGenerated.{w} P

theorem continuous_val : Continuous (val : KIfy P → P) := by
  exact continuous_from_compactlyGenerated (id : P → P) fun S g => g.continuous

/-- A map from a compact Hausdorff space into a space is continuous into the k-ification. -/
theorem continuous_of {T : Type w} [TopologicalSpace T] [CompactSpace T] [T2Space T] {g : T → P}
    (hg : Continuous g) : Continuous fun t => (of (g t) : KIfy P) := by
  let f : (Σ i : (S : CompHaus.{w}) × C(S, P), i.fst) → P := fun x => x.1.2 x.2
  suffices ∀ i : (S : CompHaus.{w}) × C(S, P),
      Continuous[inferInstance, TopologicalSpace.compactlyGenerated.{w} P]
        (fun a : i.fst => f ⟨i, a⟩) from this ⟨CompHaus.of T, ⟨g, hg⟩⟩
  rw [← @continuous_sigma_iff]
  exact continuous_coinduced_rng

/-- A map on the product of a k-ification and a compact Hausdorff space is continuous if it is
so after any map from a compact Hausdorff space. -/
theorem continuous_prod {S : Type w} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    {Z : Type*} [TopologicalSpace Z] {F : KIfy P × S → Z}
    (hF : ∀ (T : CompHaus.{w}) (g : C(T, P)),
      Continuous fun z : T × S => F (of (g z.1), z.2)) : Continuous F := by
  let φ : P → C(S, Z) := fun p => ⟨fun s => F (of p, s),
    (hF (CompHaus.of PUnit.{w + 1}) (.const _ p)).comp
      (continuous_const.prodMk continuous_id : Continuous fun s : S => (PUnit.unit, s))⟩
  have hc : Continuous fun p : KIfy P => φ p.val :=
    continuous_from_compactlyGenerated φ fun T g =>
      (ContinuousMap.curry ⟨_, hF T g⟩).continuous
  exact continuous_eval.comp ((hc.comp continuous_fst).prodMk continuous_snd)

end KIfy

namespace Prespectrum

variable (X : Prespectrum.{u, u} A) (K : Type u) [TopologicalSpace K]

/-- The pairs of points of `K₊ × X V` in the wedge `K₊ ∨ X V`, which the smash product
identifies: `K₊` is `K` with the point `Sum.inr` added, and the wedge consists of the pairs with
a base coordinate. -/
def SmashPlusRel (V : A) (p q : (K ⊕ PUnit.{u + 1}) × X.space V) : Prop :=
  (p.1 = .inr .unit ∨ p.2 = X.base V) ∧ (q.1 = .inr .unit ∨ q.2 = X.base V)

/-- The prespectrum with levels `K₊ ∧ X V`, the quotient of the product of `K₊` and `X V` in the
compactly generated sense, whose topology is the finest with the same maps from compact Hausdorff
spaces as the product topology; its structure maps act on the coordinate in `X`. -/
def spaceTensor : Prespectrum.{u, u} A where
  space V := Quot fun p q : KIfy ((K ⊕ PUnit.{u + 1}) × X.space V) =>
    X.SmashPlusRel K V p.val q.val
  base V := Quot.mk _ (.of (.inr .unit, X.base V))
  structureMap V W h :=
    { toFun := fun pa => Quot.lift
        (fun p => Quot.mk _ (KIfy.of (p.val.1, X.structureMap V W h (p.val.2, pa.2))))
        (fun p q hpq => Quot.sound
          ⟨hpq.1.imp_right fun e => by
              change X.structureMap V W h (p.val.2, pa.2) = _
              rw [e, X.structureMap_base],
            hpq.2.imp_right fun e => by
              change X.structureMap V W h (q.val.2, pa.2) = _
              rw [e, X.structureMap_base]⟩)
        pa.1
      continuous_toFun := by
        have := A.finiteDimensional_of_mem W.1 W.2
        have : FiniteDimensional ℝ ↥(W.1 ⊓ V.1ᗮ) :=
          Submodule.finiteDimensional_of_le inf_le_left
        refine isQuotientMap_quot_mk.continuous_lift_prod_left ?_
        refine KIfy.continuous_prod fun T g => ?_
        exact continuous_quot_mk.comp (KIfy.continuous_of 
          (((continuous_fst.comp g.continuous).comp continuous_fst).prodMk
            ((X.structureMap V W h).continuous.comp
              (((continuous_snd.comp g.continuous).comp continuous_fst).prodMk continuous_snd)))) }
  structureMap_base _ _ _ _ := Quot.sound ⟨.inl rfl, .inl rfl⟩
  structureMap_infty V W h x := by
    induction x using Quot.ind with
    | mk p => exact Quot.sound ⟨.inr (X.structureMap_infty V W h p.2), .inr rfl⟩
  structureMap_self V x := by
    induction x using Quot.ind with
    | mk p =>
      exact congrArg (fun y => Quot.mk _ (KIfy.of (p.val.1, y))) (X.structureMap_self V p.val.2)
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ x a b := by
    induction x using Quot.ind with
    | mk p =>
      exact congrArg (fun y => Quot.mk _ (KIfy.of (p.val.1, y)))
        (X.structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ p.val.2 a b)


end Prespectrum

/-- The maps `K → Y`, with the topology induced by restriction along all maps of compact
Hausdorff spaces to `K`: the mapping space of compactly generated spaces, before it is
k-ified. -/
def TestMap (K : Type v) [TopologicalSpace K] (Y : Type w) [TopologicalSpace Y] : Type max v w :=
  C(K, Y)

namespace TestMap

variable {K : Type v} [TopologicalSpace K] {Y : Type w} [TopologicalSpace Y]

/-- A point of the mapping space, as a map. -/
def toMap (f : TestMap K Y) : C(K, Y) := f

instance : TopologicalSpace (TestMap K Y) :=
  ⨅ i : (T : CompHaus.{v}) × C(T, K),
    .induced (fun f : TestMap K Y => f.toMap.comp i.2) inferInstance

theorem continuous_comp (T : CompHaus.{v}) (g : C(T, K)) :
    Continuous fun f : TestMap K Y => f.toMap.comp g :=
  continuous_iInf_dom (i := (⟨T, g⟩ : (T : CompHaus.{v}) × C(T, K))) continuous_induced_dom

theorem continuous_rng {Z : Type*} [TopologicalSpace Z] {F : Z → TestMap K Y}
    (hF : ∀ (T : CompHaus.{v}) (g : C(T, K)),
      Continuous fun z => (F z).toMap.comp g) : Continuous F :=
  continuous_iInf_rng.2 fun i => continuous_induced_rng.2 (hF i.1 i.2)

theorem continuous_eval (k : K) : Continuous fun f : TestMap K Y => f.toMap k :=
  (continuous_eval_const PUnit.unit).comp
    (continuous_comp (CompHaus.of PUnit.{v + 1}) (.const _ k))

end TestMap

namespace Prespectrum

section

variable (X : Prespectrum.{u, w} A) (K : Type v) [TopologicalSpace K]

/-- The levelwise mapping spaces out of `K`, topologised through the compact Hausdorff spaces
that map to `K`, with the structure maps induced by those of `X`. -/
def testCotensor : Prespectrum.{u, max v w} A where
  space V := TestMap K (X.space V)
  base V := ContinuousMap.const K (X.base V)
  structureMap V W h :=
    { toFun := fun p => (X.cotensor K).structureMap V W h (p.1.toMap, p.2)
      continuous_toFun := TestMap.continuous_rng fun T g =>
        ((X.cotensor T).structureMap V W h).continuous.comp
          (((TestMap.continuous_comp T g).comp continuous_fst).prodMk continuous_snd) }
  structureMap_base := (X.cotensor K).structureMap_base
  structureMap_infty := (X.cotensor K).structureMap_infty
  structureMap_self := (X.cotensor K).structureMap_self
  structureMap_trans := (X.cotensor K).structureMap_trans

end

variable {X : Prespectrum.{u, w} A} (K : Type v) [TopologicalSpace K]

/-- The levelwise mapping spaces `C(K, X V)` of a spectrum form a spectrum if `K` is locally
compact. -/
theorem isSpectrum_cotensor (hX : X.IsSpectrum) [LocallyCompactSpace K] :
    (X.cotensor K).IsSpectrum := by
  intro V W h
  have := A.finiteDimensional_of_mem W.1 W.2
  have : FiniteDimensional ℝ ↥(W.1 ⊓ V.1ᗮ) := Submodule.finiteDimensional_of_le inf_le_left
  let H := (hX V W h).homeomorph
  let ex : C(OnePoint ↥(W.1 ⊓ V.1ᗮ), C(K, X.space W)) →
      C(K, C(OnePoint ↥(W.1 ⊓ V.1ᗮ), X.space W)) := fun F =>
    Homeomorph.curry ((Homeomorph.curry.symm F).comp ContinuousMap.prodSwap)
  have hex : Continuous ex :=
    Homeomorph.curry.continuous.comp
      ((ContinuousMap.continuous_precomp _).comp Homeomorph.curry.symm.continuous)
  have hbase : ∀ (F : {F : C(OnePoint ↥(W.1 ⊓ V.1ᗮ), C(K, X.space W)) //
      F ∞ = (X.cotensor K).base W}) k, ex F.1 k ∞ = X.base W := by
    intro F k
    change F.1 ∞ k = X.base W
    rw [F.2]
    rfl
  let G : {F : C(OnePoint ↥(W.1 ⊓ V.1ᗮ), C(K, X.space W)) //
      F ∞ = (X.cotensor K).base W} → C(K, X.space V) := fun F =>
    ⟨fun k => H.symm ⟨ex F.1 k, hbase F k⟩,
      H.symm.continuous.comp ((ex F.1).continuous.subtype_mk _)⟩
  have hE : IsEmbedding (fun x : X.space V => (H x).1) :=
    IsEmbedding.subtypeVal.comp H.isEmbedding
  have hG : Continuous G := by
    rw [(ContinuousMap.isEmbedding_postcomp ⟨_, hE.continuous⟩ hE).continuous_iff]
    have : ((ContinuousMap.comp ⟨_, hE.continuous⟩ : C(K, X.space V) → _) ∘ G) =
        fun F => ex F.1 := by
      funext F
      refine ContinuousMap.ext fun k => ?_
      change (H (H.symm ⟨ex F.1 k, hbase F k⟩)).1 = ex F.1 k
      rw [H.apply_symm_apply]
    rw [this]
    exact hex.comp continuous_subtype_val
  let e : C(K, X.space V) ≃ₜ {F : C(OnePoint ↥(W.1 ⊓ V.1ᗮ), C(K, X.space W)) //
      F ∞ = (X.cotensor K).base W} :=
    { toFun := (X.cotensor K).adjointStructureMap V W h
      invFun := G
      left_inv := fun f => ContinuousMap.ext fun k => by
        change H.symm _ = f k
        rw [H.symm_apply_eq]
        exact Subtype.ext (ContinuousMap.ext fun a => rfl)
      right_inv := fun F => Subtype.ext (ContinuousMap.ext fun a => ContinuousMap.ext fun k =>
        congrArg (fun y : ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (X.base W) =>
          y.1 a) (H.apply_symm_apply ⟨ex F.1 k, hbase F k⟩))
      continuous_toFun :=
        ((X.cotensor K).structureMap V W h).curry.continuous.subtype_mk _
      continuous_invFun := hG }
  exact e.isHomeomorph

/-- The levelwise mapping spaces of a spectrum out of a compactly generated space form a
spectrum. -/
theorem isSpectrum_testCotensor (hX : X.IsSpectrum) [CompactlyGeneratedSpace K] :
    (X.testCotensor K).IsSpectrum := by
  intro V W h
  let H := (hX V W h).homeomorph
  let B := {F : C(OnePoint ↥(W.1 ⊓ V.1ᗮ), TestMap K (X.space W)) //
    F ∞ = (X.testCotensor K).base W}
  let E := fun T : CompHaus.{v} => (isSpectrum_cotensor T hX V W h).homeomorph
  let push : ∀ (T : CompHaus.{v}), C(T, K) → B →
      ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) ((X.cotensor T).base W) :=
    fun T g F => ⟨(⟨_, TestMap.continuous_comp T g⟩ :
        C(TestMap K (X.space W), C(T, X.space W))).comp F.1, by
      change (F.1 ∞).toMap.comp g = _
      rw [F.2]
      rfl⟩
  let pt : B → K → ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (X.base W) :=
    fun F k => ⟨(⟨_, TestMap.continuous_eval k⟩ : C(TestMap K (X.space W), X.space W)).comp F.1,
      by
        change (F.1 ∞).toMap k = _
        rw [F.2]
        rfl⟩
  let lift : ∀ (T : CompHaus.{v}), C(T, K) → B → C(T, X.space V) := fun T g F =>
    (E T).symm (push T g F)
  have key : ∀ (T : CompHaus.{v}) (g : C(T, K)) (F : B),
      (fun t => H.symm (pt F (g t))) = ⇑(lift T g F) := by
    intro T g F
    funext t
    rw [H.symm_apply_eq]
    exact Subtype.ext (ContinuousMap.ext fun a => (congrArg
      (fun y : ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) ((X.cotensor T).base W) =>
        (show C(T, X.space W) from y.1 a) t) ((E T).apply_symm_apply (push T g F))).symm)
  let G : B → TestMap K (X.space V) := fun F =>
    (⟨fun k => H.symm (pt F k), continuous_from_compactlyGeneratedSpace _ fun T _ _ _ g hg => by
      change Continuous fun t => H.symm (pt F (g t))
      have e : (fun t => H.symm (pt F (g t))) = ⇑(lift (CompHaus.of T) ⟨g, hg⟩ F) :=
        key (CompHaus.of T) ⟨g, hg⟩ F
      rw [e]
      exact ContinuousMap.continuous _⟩ : C(K, X.space V))
  have hG : Continuous G := by
    refine TestMap.continuous_rng fun T g => ?_
    have : (fun F => (G F).toMap.comp g) =
        fun F => lift T g F :=
      funext fun F => ContinuousMap.ext fun t => congrFun (key T g F) t
    rw [this]
    exact (E T).symm.continuous.comp
      (((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val).subtype_mk _)
  let e : TestMap K (X.space V) ≃ₜ B :=
    { toFun := (X.testCotensor K).adjointStructureMap V W h
      invFun := G
      left_inv := fun f => ContinuousMap.ext fun k => by
        change H.symm _ = _
        rw [H.symm_apply_eq]
        exact Subtype.ext (ContinuousMap.ext fun a => rfl)
      right_inv := fun F => Subtype.ext (ContinuousMap.ext fun a => ContinuousMap.ext fun k =>
        congrArg (fun y : ContinuousMap.BasedMap (∞ : OnePoint ↥(W.1 ⊓ V.1ᗮ)) (X.base W) =>
          y.1 a) (H.apply_symm_apply (pt F k)))
      continuous_toFun :=
        ((X.testCotensor K).structureMap V W h).curry.continuous.subtype_mk _
      continuous_invFun := hG }
  exact e.isHomeomorph

end Prespectrum

namespace Spectrum

/-- The cotensor `X^K` of a spectrum `X` by an unpointed compactly generated space `K`: its level
at `V` is the space of all maps `K → X V`, based at the constant map at the base point, with the
structure maps induced by those of `X`.

The source k-ifies the spaces of maps. Here they keep a coarser topology, with the same maps from
compact Hausdorff spaces: the k-ified ones need not form a spectrum in the sense of
`CoordinateFree.Spectrum`, whose loop spaces are not k-ified.

Convention: mapping spaces have the compactly generated topology (tested on compact Hausdorff spaces mapping to `K`; the compact-open one if `K` is Hausdorff), not k-ified again: `CoordinateFree.Spectrum` takes loop spaces compact-open. The levels of `X` are any spaces.

See more: rezk-hopkins-miller-notes p.18
See more: rezk-hopkins-miller-notes p.18 -/
def spaceCotensor (X : Spectrum.{u, w} A) (K : Type v) [TopologicalSpace K]
    [CompactlyGeneratedSpace K] : Spectrum.{u, max v w} A :=
  ⟨X.obj.testCotensor K, Prespectrum.isSpectrum_testCotensor K X.property⟩

/-- The tensor `K ⊗ X` of a spectrum `X` with an unpointed space `K`: the spectrification of the
prespectrum with levels `K₊ ∧ X V` and structure maps induced by those of `X`.

The source spectrifies among compactly generated spaces. Here the spectrification is left adjoint to
the inclusion of `CoordinateFree.Spectrum`, whose levels are any spaces and whose loop spaces have
the compact-open topology, not k-ified.

Convention: products and smash products are those of compactly generated spaces: the product is k-ified and the smash product is its quotient. `K` and the levels of `X` may be any spaces; only their k-ifications matter for the levels `K₊ ∧ X V`. The spectrification is that of `CoordinateFree.Spectrum`, with loop spaces that are not k-ified, unlike the source's.

See more: rezk-hopkins-miller-notes p.18
See more: rezk-hopkins-miller-notes p.18 -/
def spaceTensor (X : Spectrum.{u, u} A) (K : Type u) [TopologicalSpace K] : Spectrum.{u, u} A :=
  (spectrificationFunctor A).obj (X.obj.spaceTensor K)

end Spectrum

end CoordinateFree
