/-
Naturality of the canonical interchange.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical

/-!
# Naturality of the canonical interchange

Fused operators of maps of the four sectors carry the interchange of the one configuration to that
of the other, when the fused operator of two maps of the vacuum sectors of the middle defects is
the map of the vacuum sector of their fusion, and the maps of the two lower sectors pull maps into
vacuum sectors that commute with the continued upper halves back to such maps.

## Main results

* `FieldTheoryResults.ConformalNets.IsInterchange.natural`: naturality.
-/

open VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval

variable {A B C : Net} {D₁ E₁ G₁ : BicolouredNet A B} {D₂ E₂ G₂ : BicolouredNet B C}
  {F₁ F F₂ : BicolouredNet A C} {φ : BicolouredNet.Fusion D₁ D₂ F₁}
  {ψ : BicolouredNet.Fusion E₁ E₂ F} {χ : BicolouredNet.Fusion G₁ G₂ F₂}
  {S : StandardForm (B.alg gluingInterval).alg} {S₁ : StandardForm (E₁.alg standard).alg}
  {S₂ : StandardForm (E₂.alg standard).alg} {S₀ : StandardForm (F.alg standard).alg}
  {H : Sector D₁ E₁} {H' : Sector E₁ G₁} {K : Sector D₂ E₂} {K' : Sector E₂ G₂}
  {L : Sector F₁ F} {L' : Sector F F₂} {X : Sector F₁ F₂} {V : Sector D₁ G₁}
  {W : Sector D₂ G₂} {Y : Sector F₁ F₂} {H₀ : Sector E₁ E₁} {K₀ : Sector E₂ E₂}
  {L₀ : Sector F F} {cV : VerticalFusion S₁ H H' V} {cW : VerticalFusion S₂ K K' W}
  {cL : HorizontalFusion S φ ψ H K L} {cL' : HorizontalFusion S ψ χ H' K' L'}
  {cX : VerticalFusion S₀ L L' X} {cY : HorizontalFusion S φ χ V W Y}
  {c₀ : HorizontalFusion S ψ ψ H₀ K₀ L₀} {u₁ : S₁.space ≃ₗᵢ[ℂ] H₀.space}
  {u₂ : S₂.space ≃ₗᵢ[ℂ] K₀.space} {u₀ : S₀.space ≃ₗᵢ[ℂ] L₀.space} {U : Y.space ≃ₗᵢ[ℂ] X.space}

variable {At Bt Ct : Net} {D₁t E₁t G₁t : BicolouredNet At Bt} {D₂t E₂t G₂t : BicolouredNet Bt Ct}
  {F₁t Ft F₂t : BicolouredNet At Ct} {φt : BicolouredNet.Fusion D₁t D₂t F₁t}
  {ψt : BicolouredNet.Fusion E₁t E₂t Ft} {χt : BicolouredNet.Fusion G₁t G₂t F₂t}
  {St : StandardForm (Bt.alg gluingInterval).alg} {S₁t : StandardForm (E₁t.alg standard).alg}
  {S₂t : StandardForm (E₂t.alg standard).alg} {S₀t : StandardForm (Ft.alg standard).alg}
  {Ht : Sector D₁t E₁t} {Ht' : Sector E₁t G₁t} {Kt : Sector D₂t E₂t} {Kt' : Sector E₂t G₂t}
  {Lt : Sector F₁t Ft} {Lt' : Sector Ft F₂t} {Xt : Sector F₁t F₂t} {Vt : Sector D₁t G₁t}
  {Wt : Sector D₂t G₂t} {Yt : Sector F₁t F₂t} {H₀t : Sector E₁t E₁t} {K₀t : Sector E₂t E₂t}
  {L₀t : Sector Ft Ft} {cVt : VerticalFusion S₁t Ht Ht' Vt} {cWt : VerticalFusion S₂t Kt Kt' Wt}
  {cLt : HorizontalFusion St φt ψt Ht Kt Lt} {cLt' : HorizontalFusion St ψt χt Ht' Kt' Lt'}
  {cXt : VerticalFusion S₀t Lt Lt' Xt} {cYt : HorizontalFusion St φt χt Vt Wt Yt}
  {c₀t : HorizontalFusion St ψt ψt H₀t K₀t L₀t} {u₁t : S₁t.space ≃ₗᵢ[ℂ] H₀t.space}
  {u₂t : S₂t.space ≃ₗᵢ[ℂ] K₀t.space} {u₀t : S₀t.space ≃ₗᵢ[ℂ] L₀t.space}
  {Ut : Yt.space ≃ₗᵢ[ℂ] Xt.space}

/-- **The canonical interchange is natural.** -/
theorem IsInterchange.natural (hB : B.IsConformal) (hBt : Bt.IsConformal)
    (hE₁ : E₁t.IsDefect) (hE₂ : E₂t.IsDefect) (hH₀ : H₀t.IsVacuum) (hK₀ : K₀t.IsVacuum)
    (hu₁ : IsBimoduleUnitary S₁.toBimodule H₀.toBimodule u₁)
    (hu₂ : IsBimoduleUnitary S₂.toBimodule K₀.toBimodule u₂)
    (hu₀ : IsBimoduleUnitary S₀.toBimodule L₀.toBimodule u₀)
    (hu₁t : IsBimoduleUnitary S₁t.toBimodule H₀t.toBimodule u₁t)
    (hu₂t : IsBimoduleUnitary S₂t.toBimodule K₀t.toBimodule u₂t)
    (hu₀t : IsBimoduleUnitary S₀t.toBimodule L₀t.toBimodule u₀t)
    (h : IsInterchange cV cW cL cL' cX cY c₀ u₁ u₂ u₀ U)
    (ht : IsInterchange cVt cWt cLt cLt' cXt cYt c₀t u₁t u₂t u₀t Ut)
    {σ : NormalStarAlgHom (B.alg gluingInterval).alg (Bt.alg gluingInterval).alg}
    {σ₁ : NormalStarAlgHom (E₁.alg standard).alg (E₁t.alg standard).alg}
    {σ₂ : NormalStarAlgHom (E₂.alg standard).alg (E₂t.alg standard).alg}
    {σ₀ : NormalStarAlgHom (F.alg standard).alg (Ft.alg standard).alg}
    {Z : S.space ≃ₗᵢ[ℂ] St.space} {Z₁ : S₁.space ≃ₗᵢ[ℂ] S₁t.space}
    {Z₂ : S₂.space ≃ₗᵢ[ℂ] S₂t.space} {Z₀ : S₀.space ≃ₗᵢ[ℂ] S₀t.space}
    {e₁ : H₀.space →L[ℂ] H₀t.space} {e₂ : K₀.space →L[ℂ] K₀t.space}
    {e₀ : L₀.space →L[ℂ] L₀t.space} (he₁ : ∀ v, e₁ (u₁ v) = u₁t (Z₁ v))
    (he₂ : ∀ v, e₂ (u₂ v) = u₂t (Z₂ v)) (he₀ : ∀ v, e₀ (u₀ v) = u₀t (Z₀ v))
    (hc₀ : IsFusedOperator σ c₀.product c₀t.product Z e₁ e₂
      ((c₀t.iso.symm : L₀t.space →L[ℂ] c₀t.product.toBimodule.space) ∘L e₀ ∘L
        (c₀.iso : c₀.product.toBimodule.space →L[ℂ] L₀.space)))
    {f : H.space →L[ℂ] Ht.space} {g : K.space →L[ℂ] Kt.space}
    {f' : H'.space →L[ℂ] Ht'.space} {g' : K'.space →L[ℂ] Kt'.space}
    {fV : V.space →L[ℂ] Vt.space} {fW : W.space →L[ℂ] Wt.space}
    {fL : L.space →L[ℂ] Lt.space} {fL' : L'.space →L[ℂ] Lt'.space}
    {fX : X.space →L[ℂ] Xt.space} {fY : Y.space →L[ℂ] Yt.space}
    (hfV : IsFusedOperator σ₁ cV.product cVt.product Z₁ f f'
      ((cVt.iso.symm : Vt.space →L[ℂ] cVt.product.toBimodule.space) ∘L fV ∘L
        (cV.iso : cV.product.toBimodule.space →L[ℂ] V.space)))
    (hfW : IsFusedOperator σ₂ cW.product cWt.product Z₂ g g'
      ((cWt.iso.symm : Wt.space →L[ℂ] cWt.product.toBimodule.space) ∘L fW ∘L
        (cW.iso : cW.product.toBimodule.space →L[ℂ] W.space)))
    (hfL : IsFusedOperator σ cL.product cLt.product Z f g
      ((cLt.iso.symm : Lt.space →L[ℂ] cLt.product.toBimodule.space) ∘L fL ∘L
        (cL.iso : cL.product.toBimodule.space →L[ℂ] L.space)))
    (hfL' : IsFusedOperator σ cL'.product cLt'.product Z f' g'
      ((cLt'.iso.symm : Lt'.space →L[ℂ] cLt'.product.toBimodule.space) ∘L fL' ∘L
        (cL'.iso : cL'.product.toBimodule.space →L[ℂ] L'.space)))
    (hfX : IsFusedOperator σ₀ cX.product cXt.product Z₀ fL fL'
      ((cXt.iso.symm : Xt.space →L[ℂ] cXt.product.toBimodule.space) ∘L fX ∘L
        (cX.iso : cX.product.toBimodule.space →L[ℂ] X.space)))
    (hfY : IsFusedOperator σ cY.product cYt.product Z fV fW
      ((cYt.iso.symm : Yt.space →L[ℂ] cYt.product.toBimodule.space) ∘L fY ∘L
        (cY.iso : cY.product.toBimodule.space →L[ℂ] Y.space)))
    (hpa : ∀ a', IsBlackEndMap Ht' H₀t a' → ∃ a, IsBlackEndMap H' H₀ a ∧ a' ∘L f' = e₁ ∘L a)
    (hpb : ∀ b', IsWhiteEndMap Kt' K₀t b' → ∃ b, IsWhiteEndMap K' K₀ b ∧ b' ∘L g' = e₂ ∘L b)
    (v : Y.space) : Ut (fY v) = fX (U v) := by
  obtain ⟨κ, t, -, hQ⟩ := exists_resolving_tests (cV := cVt) (cW := cWt) (cL := cLt) (cL' := cLt')
    (cX := cXt) (cY := cYt) (c₀ := c₀t) hBt hE₁ hE₂ hH₀ hK₀ hu₁t hu₂t hu₀t
  refine hQ.ext fun p => ?_
  obtain ⟨a, ha, ea⟩ := hpa _ (t p).isBlackEndMap
  obtain ⟨b, hb, eb⟩ := hpb _ (t p).isWhiteEndMap
  obtain ⟨s, hs, -⟩ := exists_test_resolution (cV := cV) (cW := cW) (cL := cL) (cL' := cL')
    (cX := cX) (cY := cY) (c₀ := c₀) hB hu₁ hu₂ hu₀ (T := fun _ : Unit => a)
    (T' := fun _ : Unit => b) (fun _ => ha) fun _ => hb
  let q := s ((), ())
  obtain ⟨(ea' : q.a = a), (eb' : q.b = b)⟩ := hs ((), ())
  -- the slices and fused maps correspond
  have hVa : (t p).Va ∘L fV = f ∘L q.Va := q.isSlice_first.natural (t p).isSlice_first he₁
    (fun η => by rw [ea']; exact DFunLike.congr_fun ea η) hfV
  have hWb : (t p).Wb ∘L fW = g ∘L q.Wb := q.isSlice_second.natural (t p).isSlice_second he₂
    (fun η => by rw [eb']; exact DFunLike.congr_fun eb η) hfW
  have hM : (t p).M ∘L fL' = e₀ ∘L q.M := q.isPairMap.natural q.commutesFirst
    (t p).commutesFirst (t p).isPairMap hc₀ hfL' (by rw [ea']; exact ea)
    (by rw [eb']; exact eb)
  have hQ' : (t p).Q ∘L fX = fL ∘L q.Q := q.isSlice.natural (t p).isSlice he₀
    (fun η => DFunLike.congr_fun hM η) hfX
  have hP : (t p).P ∘L fY = fL ∘L q.P := q.isPairMap_slices.natural
    (q.commutesFirst_slice hB hu₁) ((t p).commutesFirst_slice hBt hu₁t) (t p).isPairMap_slices
    hfL hfY hVa hWb
  show (t p).Q (Ut (fY v)) = (t p).Q (fX (U v))
  refine (ht (t p) (fY v)).trans ((DFunLike.congr_fun hP v).trans ?_)
  exact (congrArg fL (h q v).symm).trans (DFunLike.congr_fun hQ' (U v)).symm

end FieldTheoryResults.ConformalNets

end
