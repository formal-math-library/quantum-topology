/-
The deformation of the varieties of chains in two directions at once.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedLinearity
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedWeight
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Deformation.DualNumberPair

/-!
# The deformation in two directions

For directions `c` and `c'` the rings of the charts with two parameters of square zero form a
diagram, the fibre product over `Y_n` of the deformations in the two directions.  As the part at
`ε` of the restrictions is linear in the direction, sending the parameters to `a ε` and `b ε`
respects restrictions and weights into the deformation in the direction `a c + b c'`.

## Main definitions and results

* `CautisKamnitzer.twoParameterDeformation`: the diagram.
* `CautisKamnitzer.deformedRes_proj`, `CautisKamnitzer.deformedCoaction_proj`
-/

noncomputable section

open DualNumber TrivSqZeroExt LaurentPolynomial LaurentCoaction AlgebraicGeometry GradedRingDiagram

namespace CautisKamnitzer

variable {N n : ℕ} (hn : n < N) (c c' : Fin n → ℂ)

/-- The restriction with two parameters. -/
def twoParameterRes {U V : ChartSet n} (h : U ≤ V) :
    Pair (chartOverlap hn.le U) →ₐ[ℂ] Pair (chartOverlap hn.le V) :=
  Pair.lift ((deformedRes hn c h).comp (Pair.proj 1 0))
    ((deformedRes hn c' h).comp (Pair.proj 0 1)) fun x => by
    simp only [AlgHom.comp_apply, fst_deformedRes, Pair.fst_proj]

/-- Its parts are the restrictions in the two directions. -/
theorem proj_one_zero_twoParameterRes {U V : ChartSet n} (h : U ≤ V)
    (x : Pair (chartOverlap hn.le U)) :
    Pair.proj 1 0 (twoParameterRes hn c c' h x) = deformedRes hn c h (Pair.proj 1 0 x) :=
  Pair.proj_one_zero_lift _ _ _ x

theorem proj_zero_one_twoParameterRes {U V : ChartSet n} (h : U ≤ V)
    (x : Pair (chartOverlap hn.le U)) :
    Pair.proj 0 1 (twoParameterRes hn c c' h x) = deformedRes hn c' h (Pair.proj 0 1 x) :=
  Pair.proj_zero_one_lift _ _ _ x

/-- Without `ε` deformed functions restrict alike. -/
theorem snd_deformedRes_eq {U V : ChartSet n} (h : U ≤ V) (x : (chartOverlap hn.le U)[ε]) :
    (deformedRes hn c h x).snd =
      (deformedRes hn c h (inl x.fst)).snd + chartRes hn.le h x.snd := by
  conv_lhs => rw [← inl_fst_add_inl_snd_mul_eps x, map_add, map_mul, deformedRes_eps]
  simp [fst_deformedRes]

variable (d : ℤ) (w : Fin 2 → ℤ)

/-- The coaction with two parameters. -/
def twoParameterCoaction (U : ChartSet n) :
    Pair (chartOverlap hn.le U) →ₐ[ℂ] (Pair (chartOverlap hn.le U))[T;T⁻¹] :=
  Pair.coaction (chartCoaction hn.le d w U) (-d)

/-- The projections respect the coactions. -/
theorem mapCoeff_proj_twoParameterCoaction (e : Fin n → ℂ) (a b : ℂ) (U : ChartSet n)
    (x : Pair (chartOverlap hn.le U)) :
    mapCoeff (Pair.proj a b) (twoParameterCoaction hn d w U x) =
      deformedCoaction hn e d w U (Pair.proj a b x) :=
  Pair.mapCoeff_proj_coaction (deformedCoaction_inl hn e d w U)
    (isWeightCoaction_deformedCoaction hn e d w U).1 a b x

/-- It is a coaction. -/
theorem isCoaction_twoParameterCoaction (U : ChartSet n) :
    IsCoaction (twoParameterCoaction hn d w U) :=
  Pair.isCoaction_coaction (deformedCoaction_inl hn (0 : Fin n → ℂ) d w U)
    (isWeightCoaction_deformedCoaction hn 0 d w U).1
    ((isWeightCoaction_deformedCoaction hn 0 d w U).isCoaction
      (isDetectedBy_chartDeformedChain hn 0 U))

theorem twoParameterRes_self (U : ChartSet n) (f : Pair (chartOverlap hn.le U)) :
    twoParameterRes hn c c' (le_refl U) f = f := by
  refine Pair.ext_proj ?_ ?_
  · rw [proj_one_zero_twoParameterRes]
    exact (chartDeformation hn c 0 0).res_self U _
  · rw [proj_zero_one_twoParameterRes]
    exact (chartDeformation hn c' 0 0).res_self U _

theorem twoParameterRes_trans {U V W : ChartSet n} (h : U ≤ V) (h' : V ≤ W)
    (f : Pair (chartOverlap hn.le U)) :
    twoParameterRes hn c c' h' (twoParameterRes hn c c' h f) =
      twoParameterRes hn c c' (h.trans h') f := by
  refine Pair.ext_proj ?_ ?_
  · rw [proj_one_zero_twoParameterRes, proj_one_zero_twoParameterRes,
      proj_one_zero_twoParameterRes]
    exact (chartDeformation hn c 0 0).res_trans h h' _
  · rw [proj_zero_one_twoParameterRes, proj_zero_one_twoParameterRes,
      proj_zero_one_twoParameterRes]
    exact (chartDeformation hn c' 0 0).res_trans h h' _

/-- A map between the two-parameter rings over one of deformed rings respects the coactions. -/
theorem mapCoeff_coeff_eq {U V : ChartSet n} (a b : ℂ) (e : Fin n → ℂ)
    {φ : Pair (chartOverlap hn.le U) →ₐ[ℂ] Pair (chartOverlap hn.le V)}
    {ψ : (chartOverlap hn.le U)[ε] →ₐ[ℂ] (chartOverlap hn.le V)[ε]}
    (hφ : ∀ x, Pair.proj a b (φ x) = ψ (Pair.proj a b x))
    (hψ : ∀ x, deformedCoaction hn e d w V (ψ x) = mapCoeff ψ (deformedCoaction hn e d w U x))
    (f : Pair (chartOverlap hn.le U)) (k : ℤ) :
    Pair.proj a b ((twoParameterCoaction hn d w V (φ f)).coeff k) =
      Pair.proj a b (φ ((twoParameterCoaction hn d w U f).coeff k)) := by
  have hp (W : ChartSet n) := Pair.proj_coeff_coaction (deformedCoaction_inl hn e d w W)
    (isWeightCoaction_deformedCoaction hn e d w W).1 a b
  refine (hp V (φ f) k).trans (Eq.trans ?_ (hφ _).symm)
  rw [hφ, hψ]
  exact (coeff_mapCoeff ψ _ k).trans (congrArg ψ (hp U f k).symm)

theorem twoParameterRes_equivariant {U V : ChartSet n} (h : U ≤ V)
    (f : Pair (chartOverlap hn.le U)) :
    twoParameterCoaction hn d w V (twoParameterRes hn c c' h f) =
      mapCoeff (twoParameterRes hn c c' h) (twoParameterCoaction hn d w U f) := by
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun k => ?_)
  rw [coeff_mapCoeff]
  exact Pair.ext_proj
    (mapCoeff_coeff_eq hn d w 1 0 c (proj_one_zero_twoParameterRes hn c c' h)
      (fun x => (chartDeformation hn c d w).res_equivariant h x) f k)
    (mapCoeff_coeff_eq hn d w 0 1 c' (proj_zero_one_twoParameterRes hn c c' h)
      (fun x => (chartDeformation hn c' d w).res_equivariant h x) f k)

/-- **The deformation of `Y_n` in two directions**, both parameters of weight `-d`. -/
def twoParameterDeformation : GradedRingDiagram (ChartSet n) where
  ring U := Pair (chartOverlap hn.le U)
  res h := twoParameterRes hn c c' h
  res_self := twoParameterRes_self hn c c'
  res_trans h h' f := twoParameterRes_trans hn c c' h h' f
  coaction := twoParameterCoaction hn d w
  isCoaction := isCoaction_twoParameterCoaction hn d w
  res_equivariant h f := twoParameterRes_equivariant hn c c' d w h f

/-- Without the parameters it is the restriction. -/
theorem fst_twoParameterRes {U V : ChartSet n} (h : U ≤ V) (f : Pair (chartOverlap hn.le U)) :
    (twoParameterRes hn c c' h f).fst = chartRes hn.le h f.fst := by
  rw [← Pair.fst_proj 1 0 (twoParameterRes hn c c' h f), proj_one_zero_twoParameterRes,
    fst_deformedRes, Pair.fst_proj]

/-- The part at `ε` of a combination, restricted in the combined direction. -/
theorem snd_deformedRes_proj {e : Fin n → ℂ} (a b : ℂ) (he : e = a • c + b • c') {U V : ChartSet n}
    (h : U ≤ V) {x y z : (chartOverlap hn.le U)[ε]} (hy : y.fst = x.fst) (hz : z.fst = x.fst)
    (hs : x.snd = a • y.snd + b • z.snd) :
    (deformedRes hn e h x).snd =
      a • (deformedRes hn c h y).snd + b • (deformedRes hn c' h z).snd := by
  rw [snd_deformedRes_eq hn e h x, snd_deformedRes_eq hn c h y, snd_deformedRes_eq hn c' h z, hy,
    hz, he, snd_deformedRes_combination hn c c' a b h x.fst, hs, map_add, map_smul, map_smul,
    smul_add, smul_add]
  abel

/-- Combined parts restrict in the combined direction. -/
theorem deformedRes_proj {e : Fin n → ℂ} (a b : ℂ) (he : e = a • c + b • c') {U V : ChartSet n}
    (h : U ≤ V) (f : Pair (chartOverlap hn.le U)) :
    deformedRes hn e h (Pair.proj a b f) = Pair.proj a b (twoParameterRes hn c c' h f) :=
  TrivSqZeroExt.ext
    ((fst_deformedRes hn e h _).trans ((congrArg (chartRes hn.le h) (Pair.fst_proj a b f)).trans
      ((fst_twoParameterRes hn c c' h f).symm.trans (Pair.fst_proj a b _).symm)))
    ((snd_deformedRes_proj hn c c' a b he h
      ((Pair.fst_proj 1 0 f).trans (Pair.fst_proj a b f).symm)
      ((Pair.fst_proj 0 1 f).trans (Pair.fst_proj a b f).symm) (Pair.snd_proj_eq a b f)).trans
      ((congrArg₂ (fun u v => a • TrivSqZeroExt.snd u + b • TrivSqZeroExt.snd v)
        (proj_one_zero_twoParameterRes hn c c' h f).symm
        (proj_zero_one_twoParameterRes hn c c' h f).symm).trans
          (Pair.snd_proj_eq a b _).symm))

/-- The projections keep weights. -/
theorem deformedCoaction_proj (e : Fin n → ℂ) (a b : ℂ) {U : ChartSet n}
    {f : Pair (chartOverlap hn.le U)} {k : ℤ} (hf : twoParameterCoaction hn d w U f = C f * T k) :
    deformedCoaction hn e d w U (Pair.proj a b f) = C (Pair.proj a b f) * T k := by
  rw [← mapCoeff_proj_twoParameterCoaction hn d w e, hf, mapCoeff_C_mul_T]

end CautisKamnitzer

end
