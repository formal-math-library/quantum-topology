import Canon.Geometry.Manifold.ChernSimons.Connection
import Canon.Geometry.Manifold.ChernSimons.FlatValues

open Bundle MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The coordinates `𝔤 ≃ ℝ^ι` in a basis `e` of `𝔤 = GroupLieAlgebra I G`, as a continuous linear
equivalence of the model space `E` of `G` (the tangent space at `1`) with `ι → ℝ`.

See more: freed-remarks-chern-simons, §2, unnumbered, prose, pdf p. 5 (printed p. 5).
Catalogue: qt-con-connection-on-the-trivial-bundle-as-a-lie-algebra-valued-1-form. -/
def basisCoord (e : Module.Basis ι ℝ (GroupLieAlgebra I G)) : E ≃L[ℝ] (ι → ℝ) :=
  Module.Basis.equivFunL (𝕜 := ℝ) (E := E) e

/-- The field `A = s^*Θ` on the base `M` of a principal `G`-bundle `P`, in the coordinates of a
basis `e` of `𝔤 = GroupLieAlgebra I G`: `A_x(u) = e-coordinates of Θ_{s x}(ds_x u)`. For `Θ` a
connection and `s` a smooth section of the trivial bundle this is meant to render the printed
identification of a connection on the trivial `G`-bundle over `X` with an element of `Ω¹(X; 𝔤)`
(Freed, §2, p. 5). The print names neither `Θ` nor a section there; the pullback along a section
is read from the Appendix (p. 30). `G`, `M`, `P` are any
here: neither `G = SU(n)` nor a closed oriented `M` is asked. Neither that `Θ` is a connection
nor that `s` is a smooth section is asked: off these the value is the same formula (the pullback
of a 1-form along a map), and `mfderiv` is the junk `0` where `s` is not differentiable.
See more: freed-remarks-chern-simons, §2, unnumbered, prose, pdf p. 5 (printed p. 5).
See more: freed-remarks-chern-simons, Appendix, unnumbered, prose, pdf p. 30 (printed p. 30).
Catalogue: qt-con-connection-on-the-trivial-bundle-as-a-lie-algebra-valued-1-form. -/
def sectionField {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M}
    [ChartedSpace H' P.E] (e : Module.Basis ι ℝ (GroupLieAlgebra I G))
    (Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) (s : M → P.E) (x : M) :
    TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ) :=
  (basisCoord e : E →L[ℝ] (ι → ℝ)) ∘L
    (Θ (s x) ∘L mfderiv (𝓡 3) I' s x : TangentSpace (𝓡 3) x →L[ℝ] E)

/-- The gauge transform `g · A = g⁻¹ A g + g⁻¹ dg` of a field `A` on `M` (given by its coordinates
in a basis `e` of `𝔤 = GroupLieAlgebra I G`) by a map `g : M → G`:
`(g · A)_x = Ad_{g(x)⁻¹} ∘ A_x + θ_{g(x)} ∘ dg_x`, where `Ad` is `LieGroup.adjoint` and
`θ_h = d(L_{h⁻¹})_h` is the left Maurer–Cartan form, `g⁻¹ dg = g^*θ`. For a matrix group this is
meant to render
the printed `g⁻¹ A g + g⁻¹ dg`. That `g` is smooth is not asked here (`mfderiv` is the junk `0`
where `g` is not differentiable); the classes `FlatFieldClass` ask it.
See more: freed-remarks-chern-simons, §2, unnumbered, prose, pdf p. 6 (printed p. 6).
Catalogue: qt-con-gauge-classes-of-flat-fields-on-a-3-manifold. -/
def gaugeField (e : Module.Basis ι ℝ (GroupLieAlgebra I G)) (g : M → G)
    (A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) (x : M) :
    TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ) :=
  (basisCoord e : E →L[ℝ] (ι → ℝ)) ∘L
    (@id (TangentSpace (𝓡 3) x →L[ℝ] E)
      (LieGroup.adjoint I G (g x)⁻¹ ∘L ((basisCoord e).symm : (ι → ℝ) →L[ℝ] E) ∘L A x) +
      @id (TangentSpace (𝓡 3) x →L[ℝ] E)
        (mfderiv I I (fun b : G ↦ (g x)⁻¹ * b) (g x) ∘L mfderiv (𝓡 3) I g x))

variable [CompleteSpace E] [LieGroup I (minSmoothness ℝ 3) G] [MeasurableSpace M]

variable (M) in
/-- The gauge classes of flat fields on `M`: the flat fields `A` (`IsFlatField e A`, in the
coordinates of a basis `e` of `𝔤 = GroupLieAlgebra I G`) modulo the gauge action `g · A` of the
smooth maps `g : M → G` (`gaugeField`); `Quot` takes the equivalence relation generated. For
`G = SU(2)` and `M` a closed oriented 3-manifold this is meant to render Freed's `M_X`, the
space of gauge classes of flat connections (Freed, §6, p. 24). That identification is not
proved here: it leans on the statements that `g · -` is an action, that it keeps flatness, and
that the bridge `sectionField` carries flat connections modulo gauge transformations onto these
classes. Freed's `M_X` lies in the quotient `F_X` of `Ω¹(X; 𝔤)` by the maps `X → G`
(§2, p. 6); `F_X` itself is not declared here. `G`, `M` are arbitrary here: neither
compactness nor closedness is asked, and finiteness is not claimed.
See more: freed-remarks-chern-simons, §2, unnumbered, prose, pdf p. 6 (printed p. 6).
See more: freed-remarks-chern-simons, §6, prose before Conjecture 6.4, pdf p. 24 (printed p. 24).
Catalogue: qt-con-gauge-classes-of-flat-fields-on-a-3-manifold. -/
def FlatFieldClass (e : Module.Basis ι ℝ (GroupLieAlgebra I G)) : Type _ :=
  Quot fun A A' : {A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ) // IsFlatField e A} ↦
    ∃ g : M → G, ContMDiff (𝓡 3) I ∞ g ∧ A'.1 = gaugeField e g A.1

/-- The gauge class `[A] ∈ FlatFieldClass M e` of a flat field `A`: the quotient map, no more.
See more: freed-remarks-chern-simons, §2, unnumbered, prose, pdf p. 6 (printed p. 6).
Catalogue: qt-con-gauge-classes-of-flat-fields-on-a-3-manifold. -/
def FlatFieldClass.mk {e : Module.Basis ι ℝ (GroupLieAlgebra I G)}
    (A : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ)) (hA : IsFlatField e A) :
    FlatFieldClass M e :=
  Quot.mk _ ⟨A, hA⟩

end ChernSimons
