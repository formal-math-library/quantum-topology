import Canon.AlgebraicTopology.Spectrum.SmashProduct
import Mathlib.Analysis.InnerProductSpace.PiL2


universe u v w w'

open CategoryTheory OnePoint Module Topology

namespace CoordinateFree

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

abbrev Sphere (q : ℕ) : Type := OnePoint (EuclideanSpace ℝ (Fin q))

/-- A pairing of a coordinate-free prespectrum `E` and a based space `(X, x₀)` into a prespectrum
`Y`: based maps `E V × X → Y V` on every indexing space that commute with the structure maps. -/
@[ext]
structure SpacePairingHom {A : IndexingSet U} (E : Prespectrum.{u, w} A) {X : Type v}
    [TopologicalSpace X] (x₀ : X) (Y : Prespectrum.{u, w'} A) where
  map : ∀ V : A, C(E.space V × X, Y.space V)
  map_base_left : ∀ V x, map V (E.base V, x) = Y.base V
  map_base_right : ∀ V e, map V (e, x₀) = Y.base V
  map_structureMap : ∀ (V W : A) (h : V.1 ≤ W.1) (p : E.space V × OnePoint ↥(W.1 ⊓ V.1ᗮ)) (x : X),
    map W (E.structureMap V W h p, x) = Y.structureMap V W h (map V (p.1, x), p.2)

/-- A smash product of a coordinate-free spectrum `E` with a based space `(X, x₀)`: a spectrum with
a universal pairing of `E` and `(X, x₀)` into it. For sequential spectra the smash product with a
space is constructed as `SequentialSpectrum.smash`. -/
structure SmashWithSpace {A : IndexingSet U} (E : Spectrum.{u, w} A) {X : Type v}
    [TopologicalSpace X] (x₀ : X) where
  spectrum : Spectrum.{u, max w v} A
  unit : SpacePairingHom E.obj x₀ spectrum.obj
  universal : ∀ (Y : Spectrum.{u, max w v} A) (g : SpacePairingHom E.obj x₀ Y.obj),
    ∃! f : spectrum ⟶ Y, ∀ V, (f.hom.map V).comp (unit.map V) = g.map V

/-- A suspension of `E`: a smash product of `E` with the based circle. -/
abbrev Spectrum.SuspensionObject {A : IndexingSet U} (E : Spectrum.{u, w} A) :=
  SmashWithSpace E (∞ : Sphere 1)

def Prespectrum.function {A : IndexingSet U} (E : Prespectrum.{u, w} A) {X : Type v}
    [TopologicalSpace X] (x₀ : X) : Prespectrum.{u, max v w} A where
  space V := ContinuousMap.BasedMap x₀ (E.base V)
  base V := ⟨.const X (E.base V), rfl⟩
  structureMap V W h :=
    let c : C(C(X, E.space V) × OnePoint ↥(W.1 ⊓ V.1ᗮ), C(X, E.space W)) :=
      (E.cotensor X).structureMap V W h
    have hb : ∀ p : ContinuousMap.BasedMap x₀ (E.base V) × OnePoint ↥(W.1 ⊓ V.1ᗮ),
        c (p.1.1, p.2) x₀ = E.base W := fun p =>
      (congrArg (fun y => E.structureMap V W h (y, p.2)) p.1.2).trans
        (E.structureMap_base V W h p.2)
    { toFun := fun p => ⟨c (p.1.1, p.2), hb p⟩
      continuous_toFun :=
        (c.continuous.comp (continuous_subtype_val.prodMap continuous_id)).subtype_mk hb }
  structureMap_base V W h a := Subtype.ext ((E.cotensor X).structureMap_base V W h a)
  structureMap_infty V W h f := Subtype.ext ((E.cotensor X).structureMap_infty V W h f.1)
  structureMap_self V f := Subtype.ext ((E.cotensor X).structureMap_self V f.1)
  structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ f a b :=
    Subtype.ext ((E.cotensor X).structureMap_trans V₁ V₂ V₃ h₁₂ h₂₃ f.1 a b)

abbrev Prespectrum.loop {A : IndexingSet U} (E : Prespectrum.{u, w} A) :=
  E.function (∞ : Sphere 1)

@[ext]
structure ShiftDesuspensionHom {A : IndexingSet U} (V : A) {X : Type v} [TopologicalSpace X]
    (x₀ : X) (Y : Prespectrum.{u, w} A) where
  map : ∀ W : A, V.1 ≤ W.1 → C(OnePoint ↥(W.1 ⊓ V.1ᗮ) × X, Y.space W)
  map_infty : ∀ W h x, map W h (∞, x) = Y.base W
  map_base : ∀ W h p, map W h (p, x₀) = Y.base W
  map_structureMap : ∀ (W W' : A) (h : V.1 ≤ W.1) (h' : W.1 ≤ W'.1) (p : ↥(W.1 ⊓ V.1ᗮ))
    (a : ↥(W'.1 ⊓ W.1ᗮ)) (x : X),
    map W' (h.trans h') (OnePoint.some ⟨p.1 + a.1, add_mem (h' p.2.1) a.2.1,
        add_mem p.2.2 (Submodule.orthogonal_le h a.2.2)⟩, x) =
      Y.structureMap W W' h' (map W h (OnePoint.some p, x), OnePoint.some a)

structure ShiftDesuspension {A : IndexingSet U} (V : A) {X : Type v} [TopologicalSpace X]
    (x₀ : X) where
  spectrum : Spectrum.{u, w} A
  unit : ShiftDesuspensionHom V x₀ spectrum.obj
  universal : ∀ (Y : Spectrum.{u, w} A) (g : ShiftDesuspensionHom V x₀ Y.obj),
    ∃! f : spectrum ⟶ Y, ∀ W h, (f.hom.map W).comp (unit.map W h) = g.map W h

/-- The sphere spectra `Sⁿ` over an indexing set, `n ∈ ℤ`: for `n ≥ 0` the suspension spectra of the
sphere `Sⁿ`, and for `n = -(q + 1)` the shift desuspensions of a sphere `Sᵏ` at a level of dimension
`q + 1 + k`. The level of dimension `q + 1` and the sphere `S⁰` give such a spectrum, but an indexing
set need not have a member of that dimension. -/
def IntSphereSpectrum (A : IndexingSet U) : ℤ → Type (max u (w + 1))
  | .ofNat q => SuspensionSpectrum.{u, 0, w} A (∞ : Sphere q)
  | .negSucc q => Σ V : {V : A × ℕ // finrank ℝ V.1.1 = q + 1 + V.2},
      ShiftDesuspension.{u, 0, w} V.1.1 (∞ : Sphere V.1.2)

def IntSphereSpectrum.spectrum {A : IndexingSet U} :
    ∀ {n : ℤ}, IntSphereSpectrum.{u, w} A n → Spectrum.{u, w} A
  | .ofNat _, S => SuspensionSpectrum.spectrum S
  | .negSucc _, S => S.2.spectrum

abbrev ZeroSphereSpectrum (A : IndexingSet U) : Type (max u (w + 1)) :=
  IntSphereSpectrum.{u, w} A 0

end CoordinateFree
