import Canon.AlgebraicTopology.Spectrum.SmashProduct
import Canon.AlgebraicTopology.Spectrum.SpaceTensor
import Mathlib.Analysis.Normed.Module.FiniteDimension

universe u v w w'

open CategoryTheory OnePoint Topology

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

namespace TensorHom

/-- Maps `(K ⊗ X)_pre → Y` written as `TensorHom K X Y` are, naturally in `Y`, the maps of
prespectra `P → Y` out of the prespectrum `P` with `P_V = K₊ ∧ X_V` and structure maps
`id ∧ i_{V,W}`. Here `K₊ = K ⊕ *` and `K₊ ∧ X_V` is the quotient of `K₊ × X_V` (product
topology) by `K₊ ∨ X_V = (* × X_V) ∪ (K₊ × {*})`, which is `(K × X_V)/(K × {*})` with its added
basepoint; a map `g` goes to the map sending the class of `(k, x)` to `g_V(k, x)`. `Y` ranges
over the prespectra of the universe of `P`, since maps of prespectra join prespectra of one
universe.
See more: Rezk, Notes on the Hopkins–Miller theorem, §8.3, unnumbered (K⊗X and X^K). -/
theorem exists_equiv_hom_smashPrespectrum {A : IndexingSet U} (K : Type v) [TopologicalSpace K]
    (X : Prespectrum.{u, w} A) :
    let r : ∀ V : A, (K ⊕ PUnit.{v + 1}) × X.space V → (K ⊕ PUnit.{v + 1}) × X.space V → Prop :=
      fun V p q => (p.1 = .inr .unit ∨ p.2 = X.base V) ∧ (q.1 = .inr .unit ∨ q.2 = X.base V)
    let P : Prespectrum.{u, max v w} A :=
      { space := fun V => Quot (r V)
        base := fun V => Quot.mk (r V) (.inr .unit, X.base V)
        structureMap := fun V W h =>
          { toFun := fun pa => Quot.lift
              (fun p => Quot.mk (r W) (p.1, X.structureMap V W h (p.2, pa.2)))
              (by
                rintro p q ⟨hp, hq⟩
                refine Quot.sound ⟨?_, ?_⟩
                · rcases hp with hp | hp
                  · exact .inl hp
                  · exact .inr (by rw [hp, X.structureMap_base])
                · rcases hq with hq | hq
                  · exact .inl hq
                  · exact .inr (by rw [hq, X.structureMap_base]))
              pa.1
            continuous_toFun := by
              have := A.finiteDimensional_of_mem W.1 W.2
              have : FiniteDimensional ℝ ↥(W.1 ⊓ V.1ᗮ) :=
                Submodule.finiteDimensional_of_le inf_le_left
              refine isQuotientMap_quot_mk.continuous_lift_prod_left
                (f := Quot.mk (r V)) ?_
              exact continuous_quot_mk.comp ((continuous_fst.comp continuous_fst).prodMk
                ((X.structureMap V W h).continuous.comp
                  ((continuous_snd.comp continuous_fst).prodMk continuous_snd))) }
        structureMap_base := fun V W h a => Quot.sound ⟨.inl rfl, .inl rfl⟩
        structureMap_infty := fun V W h x => by
          induction x using Quot.ind with
          | mk p =>
            refine Quot.sound ⟨.inr (X.structureMap_infty V W h p.2), .inr rfl⟩
        structureMap_self := fun V x => by
          induction x using Quot.ind with
          | mk p =>
            change Quot.mk (r V) (p.1, _) = _
            rw [X.structureMap_self]
        structureMap_trans := fun V₁ V₂ V₃ h₁₂ h₂₃ x a b => by
          induction x using Quot.ind with
          | mk p =>
            change Quot.mk (r V₃) (p.1, _) = Quot.mk (r V₃) (p.1, _)
            rw [X.structureMap_trans] }
    ∃ e : ∀ Y : Prespectrum.{u, max v w} A, TensorHom K X Y ≃ (P ⟶ Y),
      (∀ Y (g : TensorHom K X Y) V k x,
        (e Y g).map V (Quot.mk (r V) (.inl k, x)) = g.map V (k, x)) ∧
      ∀ (Y Z : Prespectrum.{u, max v w} A) (f : Y ⟶ Z) (g : TensorHom K X Y)
        (g' : TensorHom K X Z), (∀ V, g'.map V = (f.map V).comp (g.map V)) →
          e Z g' = e Y g ≫ f := by
  intro r P
  have hF : ∀ (Y : Prespectrum.{u, max v w} A) (g : TensorHom K X Y) V
      (p : (K ⊕ PUnit.{v + 1}) × X.space V), (p.1 = .inr .unit ∨ p.2 = X.base V) →
      Sum.elim (fun k => g.map V (k, p.2)) (fun _ => Y.base V) p.1 = Y.base V := by
    rintro Y g V ⟨s | s, x⟩ hp
    · rcases hp with hp | hp
      · cases hp
      · cases hp
        exact g.map_base V s
    · rfl
  have hc : ∀ (Y : Prespectrum.{u, max v w} A) (g : TensorHom K X Y) V,
      Continuous fun p : (K ⊕ PUnit.{v + 1}) × X.space V =>
        Sum.elim (fun k => g.map V (k, p.2)) (fun _ => Y.base V) p.1 := by
    intro Y g V
    have : (fun p : (K ⊕ PUnit.{v + 1}) × X.space V =>
        Sum.elim (fun k => g.map V (k, p.2)) (fun _ => Y.base V) p.1) =
        Sum.elim (g.map V) (fun _ => Y.base V) ∘ Homeomorph.sumProdDistrib := by
      funext p
      obtain ⟨s | s, x⟩ := p <;> rfl
    rw [this]
    exact ((g.map V).continuous.sumElim continuous_const).comp
      Homeomorph.sumProdDistrib.continuous
  let toP : ∀ Y : Prespectrum.{u, max v w} A, TensorHom K X Y → Prespectrum.Hom P Y :=
    fun Y g =>
      ⟨fun V => ⟨Quot.lift
          (fun p => Sum.elim (fun k => g.map V (k, p.2)) (fun _ => Y.base V) p.1)
          (fun p q hpq => (hF Y g V p hpq.1).trans (hF Y g V q hpq.2).symm),
          continuous_quot_lift _ (hc Y g V)⟩,
        fun V => rfl,
        fun V W h pa => by
          obtain ⟨x, a⟩ := pa
          induction x using Quot.ind with
          | mk p =>
            obtain ⟨s | s, x⟩ := p
            · exact g.map_structureMap V W h s (x, a)
            · exact (Y.structureMap_base V W h a).symm⟩
  let ofP : ∀ Y : Prespectrum.{u, max v w} A, Prespectrum.Hom P Y → TensorHom K X Y :=
    fun Y f =>
      ⟨fun V => (f.map V).comp ⟨fun p => Quot.mk (r V) (.inl p.1, p.2),
          continuous_quot_mk.comp ((continuous_inl.comp continuous_fst).prodMk continuous_snd)⟩,
        fun V k => by
          change f.map V (Quot.mk (r V) (.inl k, X.base V)) = Y.base V
          rw [← f.map_base V]
          exact congrArg (f.map V) (Quot.sound ⟨.inr rfl, .inl rfl⟩),
        fun V W h k p => f.map_structureMap V W h (Quot.mk (r V) (.inl k, p.1), p.2)⟩
  refine ⟨fun Y => ⟨toP Y, ofP Y, fun g => ?_, fun f => ?_⟩, fun Y g V k x => rfl, ?_⟩
  · exact TensorHom.ext (funext fun V => ContinuousMap.ext fun p => rfl)
  · refine Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun x => ?_)
    induction x using Quot.ind with
    | mk p =>
      obtain ⟨s | ⟨⟩, x⟩ := p
      · rfl
      · change Y.base V = f.map V (Quot.mk (r V) (.inr .unit, x))
        rw [← f.map_base V]
        exact congrArg (f.map V) (Quot.sound ⟨.inl rfl, .inl rfl⟩)
  · intro Y Z f g g' hg
    refine Prespectrum.Hom.ext (funext fun V => ContinuousMap.ext fun x => ?_)
    induction x using Quot.ind with
    | mk p =>
      obtain ⟨s | ⟨⟩, x⟩ := p
      · exact DFunLike.congr_fun (hg V) (s, x)
      · exact (f.map_base V).symm

/-- For a tensor datum `T` of `K` and a spectrum `X` (the spectrum `K ⊗ X = ℓ((K ⊗ X)_pre)` with
its unit `η`), maps of spectra `K ⊗ X → Y` are the maps `TensorHom K X Y`, by `f ↦ f ∘ η`, for
every spectrum `Y`. With the bijection above, `TensorHom K X Y` is `SU(ℓ((K ⊗ X)_pre), Y)`.
See more: Rezk, Notes on the Hopkins–Miller theorem, §8.3, unnumbered (K⊗X and X^K). -/
theorem exists_equiv_hom_tensor {A : IndexingSet U} {K : Type v} [TopologicalSpace K]
    {X : Spectrum.{u, w} A} (T : Tensor K X) (Y : Spectrum.{u, w'} A) :
    ∃ e : (T.spectrum ⟶ Y) ≃ TensorHom K X.obj Y.obj,
      ∀ f V, (e f).map V = (f.hom.map V).comp (T.unit.map V) := by
  let toT : (T.spectrum ⟶ Y) → TensorHom K X.obj Y.obj := fun f =>
    ⟨fun V => (f.hom.map V).comp (T.unit.map V),
      fun V k => by
        change f.hom.map V (T.unit.map V (k, X.obj.base V)) = _
        rw [T.unit.map_base, f.hom.map_base],
      fun V W h k p => by
        change f.hom.map W (T.unit.map W (k, X.obj.structureMap V W h p)) = _
        rw [T.unit.map_structureMap, f.hom.map_structureMap]
        rfl⟩
  refine ⟨⟨toT, fun g => (T.universal Y g).exists.choose, fun f => ?_, fun g => ?_⟩,
    fun f V => rfl⟩
  · exact (T.universal Y (toT f)).unique (T.universal Y (toT f)).exists.choose_spec
      fun V => rfl
  · exact TensorHom.ext (funext (T.universal Y g).exists.choose_spec)

end TensorHom

namespace Tensor

/-- Any two tensor data `T`, `T'` of `K` and `X` are uniquely isomorphic: there is exactly one
isomorphism of spectra `e : T.spectrum ≅ T'.spectrum` carrying the unit of `T` to that of `T'`.
So `K ⊗ X = ℓ((K ⊗ X)_pre)` is determined up to unique isomorphism by its universal property.
See more: Rezk, Notes on the Hopkins–Miller theorem, §8.3, unnumbered (K⊗X and X^K). -/
theorem existsUnique_iso {A : IndexingSet U} {K : Type v} [TopologicalSpace K]
    {X : Spectrum.{u, w} A} (T T' : Tensor.{u, v, w, w'} K X) :
    ∃! e : T.spectrum ≅ T'.spectrum,
      ∀ V, (e.hom.hom.map V).comp (T.unit.map V) = T'.unit.map V := by
  obtain ⟨φ, hφ, -⟩ := T.universal T'.spectrum T'.unit
  obtain ⟨ψ, hψ, -⟩ := T'.universal T.spectrum T.unit
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    refine (T.universal T.spectrum T.unit).unique (y₁ := φ ≫ ψ) (y₂ := 𝟙 _) (fun V => ?_)
      (fun V => rfl)
    change (ψ.hom.map V).comp ((φ.hom.map V).comp (T.unit.map V)) = _
    rw [hφ, hψ]
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    refine (T'.universal T'.spectrum T'.unit).unique (y₁ := ψ ≫ φ) (y₂ := 𝟙 _) (fun V => ?_)
      (fun V => rfl)
    change (φ.hom.map V).comp ((ψ.hom.map V).comp (T'.unit.map V)) = _
    rw [hψ, hφ]
  refine ⟨⟨φ, ψ, hφψ, hψφ⟩, hφ, fun e he => Iso.ext ?_⟩
  exact (T.universal T'.spectrum T'.unit).unique he hφ

end Tensor

namespace Prespectrum.cotensor

/-- If every adjoint structure map `î_{V,W} : X_V → Ω^{W-V} X_W` of a prespectrum `X` is a
homeomorphism (`X` is a spectrum), then so is every adjoint structure map of the cotensor `X^K`,
`map(K, X_V) → Ω^{W-V} map(K, X_W)`, for `K` locally compact: with the plain compact-open
topology this is the regime on `K` in which the exchange
`map(K, Ω^{W-V} X_W) ≅ Ω^{W-V} map(K, X_W)` holds (the source works with compactly generated
spaces and k-ified mapping spaces, where no condition on `K` is needed).
See more: Rezk, Notes on the Hopkins–Miller theorem, §8.3, unnumbered (K⊗X and X^K). -/
theorem isSpectrum_of_isSpectrum {A : IndexingSet U} (X : Prespectrum.{u, w} A)
    (hX : Prespectrum.IsSpectrum X) (K : Type v) [TopologicalSpace K] [LocallyCompactSpace K] :
    Prespectrum.IsSpectrum (X.cotensor K) :=
  Prespectrum.isSpectrum_cotensor K hX

end Prespectrum.cotensor

end CoordinateFree
