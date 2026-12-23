/-
Defects and their fusions carried along an isomorphism of a net.
-/
import Canon.ConformalNet.Sector
import Canon.ConformalNet.Fusion
import Canon.Lemmas.ConformalNet.TensorDefect
import Canon.Lemmas.VonNeumann.ConnesFusion.PullMiddle

/-!
# A change of the middle net

A natural family of homomorphisms `θ` from a net `B` to a net `B'` turns defects and sectors with
`B'` on one side into defects and sectors with `B` there, the algebras and spaces unchanged. When
`θ` is bijective a fusion over `B'` is a fusion over `B`.

## Main definitions

* `ConformalNet.BicolouredNet.blackAlong`, `ConformalNet.BicolouredNet.whiteAlong`: the defects.
* `ConformalNet.Sector.blackAlong`, `ConformalNet.Sector.whiteAlong`: the sectors.
* `ConformalNet.BicolouredNet.Fusion.middleAlong`: the fusion.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B B' C : Net}

/-- A natural family of homomorphisms from the algebras of one net to those of another. -/
structure NetHom (B B' : Net) where
  /-- The homomorphism on one interval. -/
  hom : ∀ K : Interval, NormalStarAlgHom (B.alg K).alg (B'.alg K).alg
  /-- Naturality. -/
  natural : ∀ {K L : Interval} (f : Interval.Emb K L) x,
    hom L (B.map f x) = B'.map f (hom K x)

namespace NetHom

/-- A homomorphism of nets on one interval, as a linear map. -/
def linear (θ : NetHom B B') (K : Interval) : (B.alg K).Elements →ₗ[ℂ] (B'.alg K).Elements :=
  (θ.hom K).toStarAlgHom.toAlgHom.toLinearMap

end NetHom

namespace BicolouredNet

/-- A defect whose black net is changed along a homomorphism. -/
def blackAlong (θ : NetHom B B') (D : BicolouredNet A B') : BicolouredNet A B where
  alg := D.alg
  map := D.map
  white := D.white
  black g := D.black g ∘ₗ θ.linear _
  map_oriented := D.map_oriented
  white_oriented := D.white_oriented
  black_oriented g := (D.black_oriented g).comp (IsOrientedHom.of_hom (θ.hom _))
    ⟨fun h => iff_of_true h True.intro, fun h => h.2 True.intro⟩
  map_injective := D.map_injective
  map_id := D.map_id
  map_comp := D.map_comp
  white_comp := D.white_comp
  black_comp g f x := (D.black_comp g f _).trans (congrArg (D.black g) (θ.natural f x).symm)
  map_white := D.map_white
  map_black f g _ := D.map_black f g _

/-- A defect whose white net is changed along a homomorphism. -/
def whiteAlong (θ : NetHom B B') (E : BicolouredNet B' C) : BicolouredNet B C where
  alg := E.alg
  map := E.map
  white g := E.white g ∘ₗ θ.linear _
  black := E.black
  map_oriented := E.map_oriented
  white_oriented g := (E.white_oriented g).comp (IsOrientedHom.of_hom (θ.hom _))
    ⟨fun h => iff_of_true h True.intro, fun h => h.2 True.intro⟩
  black_oriented := E.black_oriented
  map_injective := E.map_injective
  map_id := E.map_id
  map_comp := E.map_comp
  white_comp g f x := (E.white_comp g f _).trans (congrArg (E.white g) (θ.natural f x).symm)
  black_comp := E.black_comp
  map_white f g _ := E.map_white f g _
  map_black := E.map_black

end BicolouredNet

namespace Sector

/-- A sector whose black net is changed along a homomorphism. -/
def blackAlong (θ : NetHom B B') {D E : BicolouredNet A B'} (H : Sector D E) :
    Sector (D.blackAlong θ) (E.blackAlong θ) where
  space := H.space
  white := H.white
  black J h := (H.black J h).comp (θ.hom J).toStarAlgHom
  upper := H.upper
  lower := H.lower
  white_normal := H.white_normal
  black_normal J h := isNormalMap_comp (φ := fun x => (θ.hom J).toStarAlgHom x)
    (θ.hom J).isNormal (H.black_normal J h)
  upper_normal := H.upper_normal
  lower_normal := H.lower_normal
  white_incl := H.white_incl
  black_incl hJ hK h₁ h₂ x :=
    (congrArg (H.black _ hK) (θ.natural _ x)).trans (H.black_incl hJ hK h₁ h₂ _)
  upper_incl := H.upper_incl
  lower_incl := H.lower_incl
  upper_white := H.upper_white
  upper_black hJ hI h _ := H.upper_black hJ hI h _
  lower_white := H.lower_white
  lower_black hJ hI h _ := H.lower_black hJ hI h _
  white_white_comm := H.white_white_comm
  black_black_comm hJ hK h _ _ := H.black_black_comm hJ hK h _ _
  white_black_comm hJ hK x _ := H.white_black_comm hJ hK x _
  white_upper_comm := H.white_upper_comm
  black_upper_comm hJ hI h _ y := H.black_upper_comm hJ hI h _ y
  white_lower_comm := H.white_lower_comm
  black_lower_comm hJ hI h _ y := H.black_lower_comm hJ hI h _ y
  upper_lower_comm := H.upper_lower_comm

/-- A sector whose white net is changed along a homomorphism. -/
def whiteAlong (θ : NetHom B B') {D E : BicolouredNet B' C} (K : Sector D E) :
    Sector (D.whiteAlong θ) (E.whiteAlong θ) where
  space := K.space
  white J h := (K.white J h).comp (θ.hom J).toStarAlgHom
  black := K.black
  upper := K.upper
  lower := K.lower
  white_normal J h := isNormalMap_comp (φ := fun x => (θ.hom J).toStarAlgHom x)
    (θ.hom J).isNormal (K.white_normal J h)
  black_normal := K.black_normal
  upper_normal := K.upper_normal
  lower_normal := K.lower_normal
  white_incl hJ hK h₁ h₂ x :=
    (congrArg (K.white _ hK) (θ.natural _ x)).trans (K.white_incl hJ hK h₁ h₂ _)
  black_incl := K.black_incl
  upper_incl := K.upper_incl
  lower_incl := K.lower_incl
  upper_white hJ hI h _ := K.upper_white hJ hI h _
  upper_black := K.upper_black
  lower_white hJ hI h _ := K.lower_white hJ hI h _
  lower_black := K.lower_black
  white_white_comm hJ hK h _ _ := K.white_white_comm hJ hK h _ _
  black_black_comm := K.black_black_comm
  white_black_comm hJ hK _ y := K.white_black_comm hJ hK _ y
  white_upper_comm hJ hI h _ y := K.white_upper_comm hJ hI h _ y
  black_upper_comm := K.black_upper_comm
  white_lower_comm hJ hI h _ y := K.white_lower_comm hJ hI h _ y
  black_lower_comm := K.black_lower_comm
  upper_lower_comm := K.upper_lower_comm

/-- A vacuum sector stays one when the black net is changed. -/
theorem IsVacuum.blackAlong (θ : NetHom B B') {D : BicolouredNet A B'} {H : Sector D D}
    (h : H.IsVacuum) : (H.blackAlong θ).IsVacuum := by
  obtain ⟨S, U, hl, hr⟩ := h
  exact ⟨S, U, hl, hr⟩

/-- A vacuum sector stays one when the white net is changed. -/
theorem IsVacuum.whiteAlong (θ : NetHom B B') {D : BicolouredNet B' C} {H : Sector D D}
    (h : H.IsVacuum) : (H.whiteAlong θ).IsVacuum := by
  obtain ⟨S, U, hl, hr⟩ := h
  exact ⟨S, U, hl, hr⟩

/-- A gluing over one net gives, on the same space, one over an isomorphic net. -/
def Gluing.middleAlong (θ : NetHom B B') (hθ : Function.Bijective (θ.hom gluingInterval).toStarAlgHom)
    {D₁ E₁ : BicolouredNet A B'} {D₂ E₂ : BicolouredNet B' C} {H : Sector D₁ E₁}
    {K : Sector D₂ E₂} (G : Gluing H K) : Gluing (H.blackAlong θ) (K.whiteAlong θ) where
  std := G.std.pullback (θ.hom gluingInterval) hθ
  product := G.product.pullMiddle (θ.hom gluingInterval) hθ
    (LinearIsometryEquiv.refl ℂ H.space) (fun _ _ => rfl)
    (fun y v => congrArg (fun z => H.black _ isBlack_gluingBlack z v) (θ.natural toGluingBlack y))
    (LinearIsometryEquiv.refl ℂ K.space)
    (fun y v => congrArg (fun z => K.white _ isWhite_gluingWhite z v) (θ.natural toGluingWhite y))
    (fun _ _ => rfl)

end Sector

namespace BicolouredNet.Fusion

variable {D : BicolouredNet A B'} {E : BicolouredNet B' C} {F : BicolouredNet A C}

/-- **A fusion over one net is one over an isomorphic net.** -/
def middleAlong (φ : Fusion D E F) (θ : NetHom B B')
    (hθ : Function.Bijective (θ.hom gluingInterval).toStarAlgHom) :
    Fusion (D.blackAlong θ) (E.whiteAlong θ) F where
  left := φ.left
  right := φ.right
  left_natural := φ.left_natural
  right_natural := φ.right_natural
  left_white := φ.left_white
  right_black := φ.right_black
  generate := φ.generate
  realised := by
    obtain ⟨H, K, hH, hK, G, π, hinj, hn, h₁, h₂⟩ := φ.realised
    exact ⟨H.blackAlong θ, K.whiteAlong θ, hH.blackAlong θ, hK.whiteAlong θ,
      G.middleAlong θ hθ, π, hinj, hn,
      fun x ξ ξ' η hξ => h₁ x _ _ η (ContinuousLinearMap.ext fun v => DFunLike.congr_fun hξ v),
      fun y ξ η => h₂ y _ η⟩

end BicolouredNet.Fusion

end ConformalNet
