/-
The zigzag identities along any choice of the threefold tensor products.
-/
import Canon.ConformalNet.Dual
import Canon.Lemmas.ConformalNet.TensorDefect
import Canon.Lemmas.ConformalNet.Dual.DefectIsoTransport
import Canon.Lemmas.ConformalNet.Dual.FoldedUnique
import Canon.Lemmas.ConformalNet.Dual.FusionUnique
import Canon.Lemmas.ConformalNet.Dual.MiddleRelabel
import Canon.Lemmas.ConformalNet.Dual.SectorSeparable
import Canon.Lemmas.VonNeumann.ConnesFusion.Relabel

/-!
# Zigzags along any choice of tensor products and fusions

A zigzag identity only asks for some threefold tensor product, some tensor products of the defects
and some fusion of these. All of these are unique up to isomorphism, so the identity holds for
every choice: the fusion is always equivalent to the identity defect by an invertible sector.

## Main results

* `ConformalNet.BicolouredNet.TensorProduct.nonempty_iso`: tensor products of defects are
  isomorphic.
* `ConformalNet.Sector.IsVerticalFusion.congr`, `ConformalNet.Sector.IsInvertible.congr`: vertical
  fusions and invertible sectors along isomorphisms of the defects.
* `ConformalNet.Net.SatisfiesZigzag.exists_invertible`,
  `ConformalNet.Net.SatisfiesZigzag'.exists_invertible`: the two identities for all choices.
-/

open VonNeumannAlgebra TopologicalSpace

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval

namespace BicolouredNet.TensorProduct

variable {A A' B B' P Q : Net} {τ : Net.TensorProduct A A' P} {σ : Net.TensorProduct B B' Q}
  {D : BicolouredNet A B} {E : BicolouredNet A' B'} {F F' : BicolouredNet P Q}

/-- **Two tensor products of the same defects are isomorphic.** -/
theorem nonempty_iso (h : TensorProduct τ σ D E F) (h' : TensorProduct τ σ D E F') :
    Nonempty (DefectIso F F') := by
  have hex : ∀ I, ∃ φ : NormalStarAlgHom (F.alg I).alg (F'.alg I).alg,
      Function.Bijective φ.toStarAlgHom ∧ ∀ z, h'.iso I (φ z) = h.iso I z := fun I => by
    obtain ⟨ι, hι, hι'⟩ := (h'.iso I).exists_inverse (h'.bijective I)
    have h₁ : ∀ z, ι (h'.iso I z) = z := fun z => congrArg (fun f => f z) hι
    have h₂ : ∀ w, h'.iso I (ι w) = w := fun w => congrArg (fun f => f w) hι'
    refine ⟨ι.comp (h.iso I), ⟨fun z z' e => (h.bijective I).1
      (((h₂ _).symm.trans (congrArg (h'.iso I) e)).trans (h₂ _)), fun w => ?_⟩, fun z => h₂ _⟩
    obtain ⟨z, hz⟩ := (h.bijective I).2 (h'.iso I w)
    exact ⟨z, (congrArg ι hz).trans (h₁ w)⟩
  choose φ hφ hφe using hex
  refine ⟨⟨φ, hφ, fun {I J} f z => ?_, fun {K I} g z => ?_, fun {K I} g z => ?_⟩⟩
  · have h₁ := (IsOrientedHom.of_hom (M := F.alg J) (N := F'.alg J) (φ J)).comp
      (F.map_oriented f) (r := f.IsPreserving)
      ⟨fun h => iff_of_true True.intro h, fun h => h.1 True.intro⟩
    have h₂ := (F'.map_oriented f).comp
      (IsOrientedHom.of_hom (M := F.alg I) (N := F'.alg I) (φ I)) (r := f.IsPreserving)
      ⟨fun h => iff_of_true h True.intro, fun h => h.2 True.intro⟩
    refine LinearMap.congr_fun (h₁.ext_of_tensor h₂ (h.iso I) (h.bijective I)
      (fun w x hw => ?_) fun w y hw => ?_) z
    · refine (h'.bijective J).1 (((hφe J _).trans (h.map_left f w x hw)).trans ?_)
      exact (h'.map_left f _ x ((hφe I _).trans hw)).symm
    · refine (h'.bijective J).1 (((hφe J _).trans (h.map_right f w y hw)).trans ?_)
      exact (h'.map_right f _ y ((hφe I _).trans hw)).symm
  · have h₁ := (IsOrientedHom.of_hom (M := F.alg I) (N := F'.alg I) (φ I)).comp
      (F.white_oriented g) (r := g.IsPreserving)
      ⟨fun h => iff_of_true True.intro h, fun h => h.1 True.intro⟩
    refine LinearMap.congr_fun (τ.hom_ext h₁ (F'.white_oriented g)
      (fun w x hw => ?_) fun w y hw => ?_) z
    · exact (h'.bijective I).1 (((hφe I _).trans (h.white_left g w x hw)).trans
        (h'.white_left g w x hw).symm)
    · exact (h'.bijective I).1 (((hφe I _).trans (h.white_right g w y hw)).trans
        (h'.white_right g w y hw).symm)
  · have h₁ := (IsOrientedHom.of_hom (M := F.alg I) (N := F'.alg I) (φ I)).comp
      (F.black_oriented g) (r := g.IsPreserving)
      ⟨fun h => iff_of_true True.intro h, fun h => h.1 True.intro⟩
    refine LinearMap.congr_fun (σ.hom_ext h₁ (F'.black_oriented g)
      (fun w x hw => ?_) fun w y hw => ?_) z
    · exact (h'.bijective I).1 (((hφe I _).trans (h.black_left g w x hw)).trans
        (h'.black_left g w x hw).symm)
    · exact (h'.bijective I).1 (((hφe I _).trans (h.black_right g w y hw)).trans
        (h'.black_right g w y hw).symm)

variable {P' Q' : Net}

/-- A tensor product of defects read over an isomorphic white net. -/
def whiteAlong (h : TensorProduct τ σ D E F) (θ : NetHom P' P) {τ' : Net.TensorProduct A A' P'}
    (hτ : ∀ K z, τ'.iso K z = τ.iso K (θ.hom K z)) : TensorProduct τ' σ D E (F.whiteAlong θ) where
  iso := h.iso
  bijective := h.bijective
  map_left := h.map_left
  map_right := h.map_right
  white_left {K _} g z x hz := h.white_left g (θ.hom K z) x ((hτ K z).symm.trans hz)
  white_right {K _} g z y hz := h.white_right g (θ.hom K z) y ((hτ K z).symm.trans hz)
  black_left := h.black_left
  black_right := h.black_right

/-- A tensor product of defects read over an isomorphic black net. -/
def blackAlong (h : TensorProduct τ σ D E F) (θ : NetHom Q' Q) {σ' : Net.TensorProduct B B' Q'}
    (hσ : ∀ K z, σ'.iso K z = σ.iso K (θ.hom K z)) : TensorProduct τ σ' D E (F.blackAlong θ) where
  iso := h.iso
  bijective := h.bijective
  map_left := h.map_left
  map_right := h.map_right
  white_left := h.white_left
  white_right := h.white_right
  black_left {K _} g z x hz := h.black_left g (θ.hom K z) x ((hσ K z).symm.trans hz)
  black_right {K _} g z y hz := h.black_right g (θ.hom K z) y ((hσ K z).symm.trans hz)

end BicolouredNet.TensorProduct

namespace Sector

variable {A B : Net}

/-- A vertical fusion along isomorphisms of all three defects. -/
theorem IsVerticalFusion.congr {D D' E E' F F' : BicolouredNet A B} {H : Sector D E}
    {K : Sector E F} {L : Sector D F} (h : IsVerticalFusion H K L)
    (δ : DefectIso D' D) (ε : DefectIso E' E) (κ : DefectIso F' F) :
    IsVerticalFusion ((H.congrUpper δ).congrLower ε) ((K.congrUpper ε).congrLower κ)
      ((L.congrUpper δ).congrLower κ) := by
  obtain ⟨S, R, U, hl, hr⟩ := h
  let S' := S.pullback (ε.hom standard) (ε.bijective standard)
  obtain ⟨R'⟩ := S'.nonempty_relativeTensorProduct ((H.congrUpper δ).congrLower ε).toBimodule
    ((K.congrUpper ε).congrLower κ).toBimodule
  have hlow : ∀ {D E E' : BicolouredNet A B} (M : Sector D E) (α : DefectIso E' E) y,
      ((M.congrLower α).toBimodule.right y).unop = (M.toBimodule.right (α.hom _ y)).unop :=
    fun M α y => congrArg (M.lower _ isLower_standard_reverse) (α.natural standard.flip y)
  obtain ⟨e, hel, her⟩ := R'.exists_unitary_relabel R (ε.hom standard) (ε.bijective standard)
    (LinearIsometryEquiv.refl ℂ H.space)
    (fun n v => congrArg (fun T : H.space →L[ℂ] H.space => T v) (hlow (H.congrUpper δ) ε n))
    (LinearIsometryEquiv.refl ℂ K.space) (fun _ _ => rfl)
  refine ⟨S', R', e.trans U, fun x v => ?_, fun y v => ?_⟩
  · exact (congrArg U (hel x (δ.hom standard x) (fun _ => rfl) v)).trans (hl _ (e v))
  · refine (congrArg U (her y (κ.hom standard y)
      (fun w => congrArg (fun T : K.space →L[ℂ] K.space => T w) (hlow (K.congrUpper ε) κ y))
      v)).trans ((hr _ (e v)).trans ?_)
    exact congrArg (fun T : L.space →L[ℂ] L.space => T (U (e v)))
      (hlow (L.congrUpper δ) κ y).symm

/-- **An invertible sector along isomorphisms of its defects is invertible.** -/
theorem IsInvertible.congr {D D' E E' : BicolouredNet A B} {H : Sector D E} (h : H.IsInvertible)
    (δ : DefectIso D' D) (ε : DefectIso E' E) :
    ((H.congrUpper δ).congrLower ε).IsInvertible := by
  obtain ⟨K, V, W, ⟨hV, hVv⟩, hW, hWv⟩ := h
  exact ⟨(K.congrUpper ε).congrLower δ, (V.congrUpper δ).congrLower δ,
    (W.congrUpper ε).congrLower ε, ⟨hV.congr δ ε δ, hVv.congr δ⟩, hW.congr ε δ ε, hWv.congr ε⟩

end Sector

namespace Net

variable {A B P P₀ : Net}

/-- A tensor product of nets read on an isomorphic net. -/
def TensorProduct.along (π : TensorProduct A B P₀) (θ : NetHom P P₀)
    (hθ : ∀ K, Function.Bijective (θ.hom K).toStarAlgHom) : TensorProduct A B P where
  iso K := (π.iso K).comp (θ.hom K)
  bijective K := (π.bijective K).comp (hθ K)
  map_left {_ J} f z x hz :=
    (congrArg (π.iso J) (θ.natural f z)).trans (π.map_left f _ x hz)
  map_right {_ J} f z y hz :=
    (congrArg (π.iso J) (θ.natural f z)).trans (π.map_right f _ y hz)

/-- If one fusion of two defects over a conformal net is equivalent to `G`, then every fusion is. -/
theorem exists_invertible_of_fusion {X : BicolouredNet A P} {Y : BicolouredNet P B}
    {F F' G : BicolouredNet A B} (hP : P.IsConformal) (φ : BicolouredNet.Fusion X Y F)
    (φ' : BicolouredNet.Fusion X Y F') {H : Sector F' G} (hH : H.IsInvertible)
    [SeparableSpace (F.alg standard).space] [SeparableSpace (G.alg standard).space] :
    ∃ H : Sector F G, H.IsInvertible ∧ SeparableSpace H.space := by
  obtain ⟨κ, -, -⟩ := φ.exists_iso hP φ'
  have h := hH.congr κ (DefectIso.refl G)
  exact ⟨_, h, h.separableSpace⟩

variable {T T' : Net} {τ : TensorProduct A B T} {τ' : TensorProduct B A T'}
  {r : BicolouredNet T trivial} {s : BicolouredNet trivial T'}

/-- **The zigzag at `A` for all choices**: over any tensor product `P` of `A ⊗ B` with `A`, the
fusion of any tensor products of `1 ⊗ s` and of `r ⊗ 1` is equivalent to the identity. -/
theorem SatisfiesZigzag.exists_invertible (h : SatisfiesZigzag τ τ' r s)
    (π : TensorProduct T A P) (hP : P.IsConformal)
    [SeparableSpace ((BicolouredNet.identity A).alg standard).space] :
    ∃ (ρ : TensorProduct A trivial A) (κ : TensorProduct trivial A A)
      (π' : TensorProduct A T' P),
      (∀ I x, ρ.iso I x = leftFactor _ x) ∧ (∀ I x, κ.iso I x = rightFactor _ x) ∧
        τ.IsAssociated τ' π π' ∧
        ∀ (X : BicolouredNet A P) (Y : BicolouredNet P A) (F : BicolouredNet A A),
          BicolouredNet.TensorProduct ρ π' (BicolouredNet.identity A) s X →
          BicolouredNet.TensorProduct π κ r (BicolouredNet.identity A) Y →
          BicolouredNet.Fusion X Y F → SeparableSpace (F.alg standard).space →
          ∃ H : Sector F (BicolouredNet.identity A), H.IsInvertible ∧ SeparableSpace H.space := by
  obtain ⟨P₀, ρ, κ, π₀, π₀', X₀, Y₀, hX₀, hY₀, F₀, φ₀, H₀, hρ, hκ, hass, -, hH₀⟩ := h
  obtain ⟨t, ht, htn, hte⟩ := π.exists_iso π₀
  let θ : NetHom P P₀ := ⟨t, fun f x => htn f x⟩
  refine ⟨ρ, κ, π₀'.along θ ht, hρ, hκ, fun I => ?_, fun X Y F hX hY φ _ => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hass I
    exact ⟨fun x a p ha hp => h₁ x a _ ha ((hte I p).trans hp),
      fun y a p b ha hp hb => h₂ y a _ b ha ((hte I p).trans hp) hb,
      fun z p b hp hb => h₃ z _ b ((hte I p).trans hp) hb⟩
  · obtain ⟨δ⟩ := hX.nonempty_iso (hX₀.blackAlong θ fun _ _ => rfl)
    obtain ⟨ε⟩ := hY.nonempty_iso (hY₀.whiteAlong θ fun K z => (hte K z).symm)
    exact exists_invertible_of_fusion hP φ
      ((φ₀.middleAlong θ (ht gluingInterval)).congr δ ε (DefectIso.refl F₀)) hH₀

/-- **The zigzag at `B` for all choices**: over any tensor product `P` of `B ⊗ A` with `B`, the
fusion of any tensor products of `s ⊗ 1` and of `1 ⊗ r` is equivalent to the identity. -/
theorem SatisfiesZigzag'.exists_invertible (h : SatisfiesZigzag' τ τ' r s)
    (π : TensorProduct T' B P) (hP : P.IsConformal)
    [SeparableSpace ((BicolouredNet.identity B).alg standard).space] :
    ∃ (κ : TensorProduct trivial B B) (ρ : TensorProduct B trivial B)
      (π' : TensorProduct B T P),
      (∀ I x, κ.iso I x = rightFactor _ x) ∧ (∀ I x, ρ.iso I x = leftFactor _ x) ∧
        τ'.IsAssociated τ π π' ∧
        ∀ (X : BicolouredNet B P) (Y : BicolouredNet P B) (F : BicolouredNet B B),
          BicolouredNet.TensorProduct κ π s (BicolouredNet.identity B) X →
          BicolouredNet.TensorProduct π' ρ (BicolouredNet.identity B) r Y →
          BicolouredNet.Fusion X Y F → SeparableSpace (F.alg standard).space →
          ∃ H : Sector F (BicolouredNet.identity B), H.IsInvertible ∧ SeparableSpace H.space := by
  obtain ⟨P₀, κ, ρ, π₀, π₀', X₀, Y₀, hX₀, hY₀, F₀, φ₀, H₀, hκ, hρ, hass, -, hH₀⟩ := h
  obtain ⟨t, ht, htn, hte⟩ := π.exists_iso π₀
  let θ : NetHom P P₀ := ⟨t, fun f x => htn f x⟩
  refine ⟨κ, ρ, π₀'.along θ ht, hκ, hρ, fun I => ?_, fun X Y F hX hY φ _ => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hass I
    exact ⟨fun x a p ha hp => h₁ x a _ ha ((hte I p).trans hp),
      fun y a p b ha hp hb => h₂ y a _ b ha ((hte I p).trans hp) hb,
      fun z p b hp hb => h₃ z _ b ((hte I p).trans hp) hb⟩
  · obtain ⟨δ⟩ := hX.nonempty_iso (hX₀.blackAlong θ fun K z => (hte K z).symm)
    obtain ⟨ε⟩ := hY.nonempty_iso (hY₀.whiteAlong θ fun _ _ => rfl)
    exact exists_invertible_of_fusion hP φ
      ((φ₀.middleAlong θ (ht gluingInterval)).congr δ ε (DefectIso.refl F₀)) hH₀

end Net

end ConformalNet
