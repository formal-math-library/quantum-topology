/-
Isotony of defects on the intervals of one colour.
-/
import Canon.ConformalNet.Dual
import Canon.Lemmas.ConformalNet.Dual.SectorSeparable
import Canon.Lemmas.ConformalNet.TensorDefect
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Isotony.FusionMaps
import Canon.Lemmas.VonNeumann.ConnesFusion.Invertible

/-!
# Isotony of defects on the intervals of one colour

The maps of a defect between genuinely bicoloured intervals are injective, those of white and of
black intervals need not be. We call a defect fully isotonic if they are. Identity defects are fully
isotonic, and so are fusions and tensor products of fully isotonic defects, and all defects that are
equivalent to a fully isotonic one by an invertible sector.

## Main definitions

* `ConformalNet.BicolouredNet.IsFullyIsotonic`: isotony for all embeddings of bicoloured intervals.

## Main results

* `ConformalNet.BicolouredNet.isFullyIsotonic_identity`: identity defects.
* `ConformalNet.BicolouredNet.Fusion.isFullyIsotonic`: fusions.
* `ConformalNet.BicolouredNet.TensorProduct.isFullyIsotonic`: tensor products.
* `ConformalNet.BicolouredNet.isFullyIsotonic_iff_of_isInvertible`: equivalent defects.
-/

open Set VonNeumannAlgebra FieldTheoryResults.ConformalNets

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

variable {A B C : Net}

namespace BicolouredNet

/-- **Isotony for all embeddings of bicoloured intervals**: the maps of white and of black intervals
are injective as well. For genuinely bicoloured intervals this is part of `BicolouredNet`.

See more: bdh-conformal-nets-iv p.7
See more: bdh-conformal-nets-iv p.8 -/
structure IsFullyIsotonic (D : BicolouredNet A B) : Prop where
  /-- The maps of white intervals are injective. -/
  white : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.WhiteEmb K I),
    Function.Injective (D.white g)
  /-- The maps of black intervals are injective. -/
  black : ∀ {K : Interval} {I : BiInterval} (g : BiInterval.BlackEmb K I),
    Function.Injective (D.black g)

/-- An identity defect is fully isotonic. -/
theorem isFullyIsotonic_identity (A : Net) : (identity A).IsFullyIsotonic :=
  ⟨fun _ => A.map_injective _, fun _ => A.map_injective _⟩

variable {D : BicolouredNet A B}

/-- An isomorphism of defects, over any isomorphisms of the nets, keeps full isotony. -/
theorem IsFullyIsotonic.of_defectIsoOver {A' B' : Net} {D' : BicolouredNet A' B'} {α : NetIso A A'}
    {β : NetIso B B'} (h : D.IsFullyIsotonic) (δ : DefectIsoOver α β D D') :
    D'.IsFullyIsotonic where
  white {K I} g x y hxy := by
    obtain ⟨x, rfl⟩ := (α.bijective K).2 x
    obtain ⟨y, rfl⟩ := (α.bijective K).2 y
    exact congrArg _ (h.white g ((δ.bijective I).1
      ((δ.natural_white g x).trans (hxy.trans (δ.natural_white g y).symm))))
  black {K I} g x y hxy := by
    obtain ⟨x, rfl⟩ := (β.bijective K).2 x
    obtain ⟨y, rfl⟩ := (β.bijective K).2 y
    exact congrArg _ (h.black g ((δ.bijective I).1
      ((δ.natural_black g x).trans (hxy.trans (δ.natural_black g y).symm))))

/-- **The fusion of two fully isotonic defects is fully isotonic.** -/
theorem Fusion.isFullyIsotonic {E : BicolouredNet B C} {F : BicolouredNet A C} (φ : Fusion D E F)
    (hB : B.SatisfiesAxioms) (hD : D.IsFullyIsotonic) (hE : E.IsFullyIsotonic) :
    F.IsFullyIsotonic where
  white {K I} g := by
    let g' : BiInterval.WhiteEmb K I.leftPart :=
      ⟨g.toEmb.corestrict I.leftPart.toInterval (by
        rintro _ ⟨x, rfl⟩
        exact ⟨(g.toFun x).2.1, (g.neg x).le.trans (by norm_num [BiInterval.leftPart])⟩), g.neg⟩
    have h : F.white g = φ.left I ∘ D.white g' := funext fun x =>
      (φ.left_white g g' (fun _ => rfl) x).symm
    exact h ▸ (φ.left_injective hB hE.white I).comp (hD.white g')
  black {K I} g := by
    let g' : BiInterval.BlackEmb K I.rightPart :=
      ⟨g.toEmb.corestrict I.rightPart.toInterval (by
        rintro _ ⟨x, rfl⟩
        exact ⟨(by norm_num [BiInterval.rightPart] : I.rightPart.lo ≤ 0).trans (g.pos x).le,
          (g.toFun x).2.2⟩), g.pos⟩
    have h : F.black g = φ.right I ∘ E.black g' := funext fun x =>
      (φ.right_black g g' (fun _ => rfl) x).symm
    exact h ▸ (φ.right_injective hB hD.black I).comp (hE.black g')

end BicolouredNet

namespace Sector

variable {D E : BicolouredNet A B} {H : Sector D E} {K : Interval} {I : BiInterval}

/-- The two halves of the circle act faithfully on an invertible sector. -/
theorem IsInvertible.injective_halves (h : H.IsInvertible) :
    Function.Injective (H.upper _ BiInterval.isUpper_standard) ∧
      Function.Injective (H.lower _ BiInterval.isLower_standard_reverse) := by
  obtain ⟨K, V, W, ⟨⟨S, R, hR⟩, T, hT⟩, ⟨S', R', U, -, hU⟩, T', U', -, hU'⟩ := h
  -- the lower half acts from the right through the identity of the coordinate
  let f : BiInterval.Emb BiInterval.standard.reverse BiInterval.standard :=
    BiInterval.Emb.incl le_rfl le_rfl
  have hf : ∀ x, E.map BiInterval.standard.flip (E.map f x) = x := fun x =>
    (E.map_comp _ f x).symm.trans (E.map_id _ x)
  refine ⟨R.left_injective_of_injective
    (hR.symm.left_injective (hT.left_injective T.rep_injective)), fun x y hxy => ?_⟩
  have hr : (H.toBimodule.right (E.map f x)).unop = (H.toBimodule.right (E.map f y)).unop := by
    show H.lower _ _ (E.map _ (E.map f x)) = H.lower _ _ (E.map _ (E.map f y))
    rw [hf, hf, hxy]
  have hr' : (R'.toBimodule.right (E.map f x)).unop = (R'.toBimodule.right (E.map f y)).unop :=
    R'.ext_tmul fun ξ η => by rw [R'.tmul_right, R'.tmul_right, hr]
  refine E.map_injective f (T'.right_injective (MulOpposite.unop_injective
    (ContinuousLinearMap.ext fun v => U'.injective ?_)))
  refine (hU' _ v).trans (Eq.trans ?_ (hU' _ v).symm)
  obtain ⟨w, hw⟩ := U.surjective (U' v)
  exact hw ▸ (hU _ w).symm.trans ((congrArg (fun T => U (T w)) hr').trans (hU _ w))

/-- A defect around the upper defect point is injective on the white intervals if these act
faithfully on a sector. -/
theorem injective_white_upper (h : ∀ J hJ, Function.Injective (H.white J hJ))
    (g : BiInterval.WhiteEmb K I) : Function.Injective (D.white g) := by
  obtain ⟨f⟩ := BiInterval.nonempty_emb I (J := BiInterval.standard) le_rfl le_rfl
  obtain ⟨c, d, hc, hcd, -, hg⟩ := (f.compWhite g).toEmb.range_eq_Icc
  have hd : d < 0 := by
    obtain ⟨x, hx⟩ : d ∈ (f.compWhite g).toEmb.range := hg ▸ right_mem_Icc.2 hcd.le
    exact hx ▸ (f.compWhite g).neg x
  let J : Interval := ⟨c, d, hcd⟩
  have hJ : J.IsWhite := ⟨(by norm_num [BiInterval.standard] : -2 < BiInterval.standard.lo).trans_le
    hc, hd⟩
  let u := (f.compWhite g).toEmb.corestrict J hg.le
  have e : ∀ x, H.upper _ BiInterval.isUpper_standard (D.map f (D.white g x)) =
      H.white J hJ (A.map u x) := fun x => by
    rw [← H.upper_white hJ BiInterval.isUpper_standard hc, ← D.white_comp, ← D.map_white]
    rfl
  exact fun x y hxy => A.map_injective u (h J hJ ((e x).symm.trans
    ((congrArg (fun z => H.upper _ BiInterval.isUpper_standard (D.map f z)) hxy).trans (e y))))

/-- A defect around the upper defect point is injective on the black intervals if these act
faithfully on a sector. -/
theorem injective_black_upper (h : ∀ J hJ, Function.Injective (H.black J hJ))
    (g : BiInterval.BlackEmb K I) : Function.Injective (D.black g) := by
  obtain ⟨f⟩ := BiInterval.nonempty_emb I (J := BiInterval.standard) le_rfl le_rfl
  obtain ⟨c, d, -, hcd, hd, hg⟩ := (f.compBlack g).toEmb.range_eq_Icc
  have hc : 0 < c := by
    obtain ⟨x, hx⟩ : c ∈ (f.compBlack g).toEmb.range := hg ▸ left_mem_Icc.2 hcd.le
    exact hx ▸ (f.compBlack g).pos x
  let J : Interval := ⟨c, d, hcd⟩
  have hJ : J.IsBlack := ⟨hc, hd.trans_lt (by norm_num [BiInterval.standard])⟩
  let u := (f.compBlack g).toEmb.corestrict J hg.le
  have e : ∀ x, H.upper _ BiInterval.isUpper_standard (D.map f (D.black g x)) =
      H.black J hJ (B.map u x) := fun x => by
    rw [← H.upper_black hJ BiInterval.isUpper_standard hd, ← D.black_comp, ← D.map_black]
    rfl
  exact fun x y hxy => B.map_injective u (h J hJ ((e x).symm.trans
    ((congrArg (fun z => H.upper _ BiInterval.isUpper_standard (D.map f z)) hxy).trans (e y))))

end Sector

namespace BicolouredNet

variable {D E : BicolouredNet A B} {H : Sector D E}

/-- If the lower one of two defects joined by an invertible sector is fully isotonic, so is the
upper one. -/
theorem IsFullyIsotonic.of_isInvertible (hE : E.IsFullyIsotonic) (hA : A.SatisfiesAxioms)
    (hB : B.SatisfiesAxioms) (h : H.IsInvertible) : D.IsFullyIsotonic := by
  let J : Interval := ⟨-(3 / 2), -1, by norm_num⟩
  let J' : Interval := ⟨1, 3 / 2, by norm_num⟩
  have hJ : J.IsWhite := ⟨by norm_num [J], by norm_num [J]⟩
  have hJ' : J'.IsBlack := ⟨by norm_num [J'], by norm_num [J']⟩
  have e := H.lower_white hJ BiInterval.isLower_standard_reverse
    (by norm_num [J, BiInterval.standard, BiInterval.reverse])
  have e' := H.lower_black hJ' BiInterval.isLower_standard_reverse
    (by norm_num [J', BiInterval.standard, BiInterval.reverse])
  have k : Function.Injective (H.white J hJ) := fun x y hxy =>
    hE.white _ (h.injective_halves.2 ((e x).trans (hxy.trans (e y).symm)))
  have k' : Function.Injective (H.black J' hJ') := fun x y hxy =>
    hE.black _ (h.injective_halves.2 ((e' x).trans (hxy.trans (e' y).symm)))
  exact ⟨H.injective_white_upper fun I hI => H.injective_white hA hJ hI k,
    H.injective_black_upper fun I hI => H.injective_black hB hJ' hI k'⟩

/-- **Full isotony is a property of equivalence classes of 1-morphisms**: of two defects joined by
an invertible sector both are fully isotonic or neither is. -/
theorem isFullyIsotonic_iff_of_isInvertible (hA : A.SatisfiesAxioms) (hB : B.SatisfiesAxioms)
    (h : H.IsInvertible) : D.IsFullyIsotonic ↔ E.IsFullyIsotonic := by
  obtain ⟨K, V, W, hV, hW⟩ := id h
  exact ⟨fun hD => hD.of_isInvertible hA hB (H := K) ⟨H, W, V, hW, hV⟩,
    fun hE => hE.of_isInvertible hA hB h⟩

end BicolouredNet

/-- A tensor product of injective homomorphisms or antihomomorphisms is injective. -/
theorem IsOrientedHom.injective_of_tensor {M N M' N' P P' : VonNeumannAlgCat.{0}} {p : Prop}
    {φ : M.Elements →ₗ[ℂ] M'.Elements} {ψ : N.Elements →ₗ[ℂ] N'.Elements}
    {χ : P.Elements →ₗ[ℂ] P'.Elements} (hφ : IsOrientedHom p φ) (hψ : IsOrientedHom p ψ)
    (hχ : IsOrientedHom p χ) (hφi : Function.Injective φ) (hψi : Function.Injective ψ)
    {e : NormalStarAlgHom P.alg (spatialTensor M.alg N.alg)}
    (he : Function.Bijective e.toStarAlgHom)
    {e' : NormalStarAlgHom P'.alg (spatialTensor M'.alg N'.alg)}
    (hl : ∀ z x, e z = leftFactor _ x → e' (χ z) = leftFactor _ (φ x))
    (hr : ∀ z y, e z = rightFactor _ y → e' (χ z) = rightFactor _ (ψ y)) :
    Function.Injective χ := by
  obtain ⟨Φ, hΦ, hΦi, hΦl, hΦr⟩ := hφ.exists_tensor hψ hφi hψi
  have hiff : p ↔ (p ↔ True) := ⟨fun h => iff_of_true h True.intro, fun h => h.2 True.intro⟩
  have h := ext_of_tensor (hΦ.comp (of_hom (N := tensorAlg M N) e) hiff)
    ((of_hom (N := tensorAlg M' N') e').comp hχ (hiff.trans Iff.comm)) e he
    (fun z x hz => (congrArg Φ hz).trans ((hΦl x).trans (hl z x hz).symm))
    fun z y hz => (congrArg Φ hz).trans ((hΦr y).trans (hr z y hz).symm)
  exact fun x y hxy => he.1 (hΦi ((LinearMap.congr_fun h x).trans
    ((congrArg e' hxy).trans (LinearMap.congr_fun h y).symm)))

namespace BicolouredNet.TensorProduct

variable {A' B' P Q : Net} {D : BicolouredNet A B} {E : BicolouredNet A' B'}
  {F : BicolouredNet P Q} {τ : Net.TensorProduct A A' P} {σ : Net.TensorProduct B B' Q}
  (φ : TensorProduct τ σ D E F) {K : Interval} {I : BiInterval}

include φ

/-- If two defects are injective on a white interval, so is their tensor product. -/
theorem white_injective {g : BiInterval.WhiteEmb K I} (hD : Function.Injective (D.white g))
    (hE : Function.Injective (E.white g)) : Function.Injective (F.white g) :=
  (D.white_oriented g).injective_of_tensor (E.white_oriented g) (F.white_oriented g) hD hE
    (τ.bijective K) (e' := φ.iso I) (φ.white_left g) (φ.white_right g)

/-- If two defects are injective on a black interval, so is their tensor product. -/
theorem black_injective {g : BiInterval.BlackEmb K I} (hD : Function.Injective (D.black g))
    (hE : Function.Injective (E.black g)) : Function.Injective (F.black g) :=
  (D.black_oriented g).injective_of_tensor (E.black_oriented g) (F.black_oriented g) hD hE
    (σ.bijective K) (e' := φ.iso I) (φ.black_left g) (φ.black_right g)

/-- **The tensor product of two fully isotonic defects is fully isotonic.** -/
theorem isFullyIsotonic (hD : D.IsFullyIsotonic) (hE : E.IsFullyIsotonic) : F.IsFullyIsotonic :=
  ⟨fun g => φ.white_injective (hD.white g) (hE.white g),
    fun g => φ.black_injective (hD.black g) (hE.black g)⟩

end BicolouredNet.TensorProduct

end ConformalNet
