/-
Coherence of the tensor product of algebras.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.Associator
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.Exchange
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorTensorLaws.RightUnit
import Canon.Lemmas.ConformalNet.ElementMap
import Canon.Lemmas.VonNeumann.ElementFunctions

/-!
# Coherence of the tensor product of algebras

The maps that reassociate, exchange and remove factors are determined on the factors, so every
two composites of them that keep the factors agree: two exchanges compose to the identity, the
pentagon and the hexagon commute, and so does the triangle of a scalar middle factor. Read
interval by interval these are the laws of the symmetric monoidal categories of nets and of
defects.

## Main results

* `FieldTheoryResults.ConformalNets.IsExchangeMap.comp_self`: the symmetry.
* `FieldTheoryResults.ConformalNets.IsExchangeMap.comp_tensorMap`,
  `FieldTheoryResults.ConformalNets.IsReassociationMap.comp_tensorMap`: exchanging factors and moving brackets
  are natural.
* `FieldTheoryResults.ConformalNets.IsReassociationMap.hexagon`: the hexagon.
* `FieldTheoryResults.ConformalNets.IsReassociationMap.pentagon`: the pentagon.
* `FieldTheoryResults.ConformalNets.IsReassociationMap.triangle`: the triangle.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

attribute [local instance 2000] homFunCoe normalFunCoe

variable {M N O R S T U V W P Q : VonNeumannAlgCat.{0}}

/-- Two homomorphisms that agree on both factors of a product agree. -/
theorem homExt_factors {ι : NormalStarAlgHom T.alg (spatialTensor M.alg N.alg)}
    (hι : Function.Bijective ι.toStarAlgHom) {Φ Ψ : NormalStarAlgHom T.alg Q.alg}
    (hl : ∀ z x, ι z = leftFactor _ x → Φ z = Ψ z)
    (hr : ∀ z y, ι z = rightFactor _ y → Φ z = Ψ z) : Φ = Ψ :=
  NormalStarAlgHom.ext fun z => by
    obtain ⟨f, hf, hfΦ⟩ := exists_isOrientedHom_eq (M := T) (N := Q) Φ
    obtain ⟨g, hg, hgΨ⟩ := exists_isOrientedHom_eq (M := T) (N := Q) Ψ
    have h : f = g := hf.ext_of_tensor hg ι hι
      (fun z x hz => (hfΦ z).symm.trans ((hl z x hz).trans (hgΨ z)))
      fun z y hz => (hfΦ z).symm.trans ((hr z y hz).trans (hgΨ z))
    exact (hfΦ z).trans ((LinearMap.congr_fun h z).trans (hgΨ z).symm)

/-- Two homomorphisms of a product bracketed to the left that agree on the three factors agree. -/
theorem homExt_three {ι : NormalStarAlgHom T.alg (spatialTensor M.alg N.alg)}
    (hι : Function.Bijective ι.toStarAlgHom)
    {π : NormalStarAlgHom P.alg (spatialTensor T.alg O.alg)}
    (hπ : Function.Bijective π.toStarAlgHom) {Φ Ψ : NormalStarAlgHom P.alg Q.alg}
    (h₁ : ∀ p a x, π p = leftFactor _ a → ι a = leftFactor _ x → Φ p = Ψ p)
    (h₂ : ∀ p a y, π p = leftFactor _ a → ι a = rightFactor _ y → Φ p = Ψ p)
    (h₃ : ∀ p z, π p = rightFactor _ z → Φ p = Ψ p) : Φ = Ψ := by
  refine homExt_factors hπ (fun p a hp => ?_) h₃
  obtain ⟨j, -, hj⟩ := π.exists_inverse hπ
  have hi : ∀ b, π (j (leftFactor _ b)) = leftFactor _ b := fun b =>
    congrArg (fun f => f (leftFactor _ b)) hj
  have h := homExt_factors hι (Φ := Φ.comp (j.comp (leftFactorHom T.alg O.alg)))
    (Ψ := Ψ.comp (j.comp (leftFactorHom T.alg O.alg)))
    (fun b x hb => h₁ _ b x (hi b) hb) fun b y hb => h₂ _ b y (hi b) hb
  rw [show p = j (leftFactor _ a) from hπ.1 (hp.trans (hi a).symm)]
  exact congrArg (fun f => f a) h

/-- **Exchanging twice gives the identity.** -/
theorem IsExchangeMap.comp_self {ι : NormalStarAlgHom T.alg (spatialTensor M.alg N.alg)}
    (hι : Function.Bijective ι.toStarAlgHom)
    {ι' : NormalStarAlgHom U.alg (spatialTensor N.alg M.alg)} {χ : NormalStarAlgHom T.alg U.alg}
    {χ' : NormalStarAlgHom U.alg T.alg} (hχ : IsExchangeMap ι ι' χ)
    (hχ' : IsExchangeMap ι' ι χ') : χ'.comp χ = NormalStarAlgHom.id T.alg := by
  refine homExt_factors hι (fun z x hz => hι.1 ?_) fun z y hz => hι.1 ?_
  · have h : ι (χ' (χ z)) = leftFactor _ x := hχ'.2 (χ z) x (hχ.1 z x hz)
    exact h.trans hz.symm
  · have h : ι (χ' (χ z)) = rightFactor _ y := hχ'.1 (χ z) y (hχ.2 z y hz)
    exact h.trans hz.symm

/-- **Exchanging is natural.** Exchanging after a tensor product of homomorphisms is the tensor
product in the other order after exchanging. -/
theorem IsExchangeMap.comp_tensorMap {M' N' T' U' : VonNeumannAlgCat.{0}}
    {ι : NormalStarAlgHom T.alg (spatialTensor M.alg N.alg)}
    {κ : NormalStarAlgHom U.alg (spatialTensor N.alg M.alg)}
    {ι' : NormalStarAlgHom T'.alg (spatialTensor M'.alg N'.alg)}
    {κ' : NormalStarAlgHom U'.alg (spatialTensor N'.alg M'.alg)}
    {χ : NormalStarAlgHom T.alg U.alg} {χ' : NormalStarAlgHom T'.alg U'.alg}
    {f : NormalStarAlgHom M.alg M'.alg} {g : NormalStarAlgHom N.alg N'.alg}
    {p : NormalStarAlgHom T.alg T'.alg} {q : NormalStarAlgHom U.alg U'.alg}
    (hχ : IsExchangeMap ι κ χ) (hχ' : IsExchangeMap ι' κ' χ') (hp : IsTensorMap ι ι' f g p)
    (hq : IsTensorMap κ κ' g f q) : χ'.comp p = q.comp χ := by
  have hκ : Function.Bijective κ'.toStarAlgHom := hq.target
  refine homExt_factors hp.source (fun z x hz => hκ.1 ?_) fun z y hz => hκ.1 ?_
  · have h₁ : κ' (χ' (p z)) = rightFactor _ (f x) := hχ'.1 (p z) (f x) (hp.1 z x hz)
    have h₂ : κ' (q (χ z)) = rightFactor _ (f x) := hq.2 (χ z) x (hχ.1 z x hz)
    exact h₁.trans h₂.symm
  · have h₁ : κ' (χ' (p z)) = leftFactor _ (g y) := hχ'.2 (p z) (g y) (hp.2 z y hz)
    have h₂ : κ' (q (χ z)) = leftFactor _ (g y) := hq.1 (χ z) y (hχ.2 z y hz)
    exact h₁.trans h₂.symm

namespace IsReassociationMap

/-- **Moving the brackets is natural.** Moving them after the tensor product of three homomorphisms
is the tensor product bracketed in the other way after moving them. -/
theorem comp_tensorMap {M' N' O' T' U' P' Q' : VonNeumannAlgCat.{0}}
    {τ : NormalStarAlgHom T.alg (spatialTensor M.alg N.alg)}
    {π : NormalStarAlgHom P.alg (spatialTensor T.alg O.alg)}
    {κ : NormalStarAlgHom U.alg (spatialTensor N.alg O.alg)}
    {ρ : NormalStarAlgHom Q.alg (spatialTensor M.alg U.alg)}
    {τ' : NormalStarAlgHom T'.alg (spatialTensor M'.alg N'.alg)}
    {π' : NormalStarAlgHom P'.alg (spatialTensor T'.alg O'.alg)}
    {κ' : NormalStarAlgHom U'.alg (spatialTensor N'.alg O'.alg)}
    {ρ' : NormalStarAlgHom Q'.alg (spatialTensor M'.alg U'.alg)}
    {a : NormalStarAlgHom P.alg Q.alg} {a' : NormalStarAlgHom P'.alg Q'.alg}
    {f : NormalStarAlgHom M.alg M'.alg} {g : NormalStarAlgHom N.alg N'.alg}
    {h : NormalStarAlgHom O.alg O'.alg} {t : NormalStarAlgHom T.alg T'.alg}
    {u : NormalStarAlgHom U.alg U'.alg} {p : NormalStarAlgHom P.alg P'.alg}
    {q : NormalStarAlgHom Q.alg Q'.alg} (ha : IsReassociationMap τ π κ ρ a)
    (ha' : IsReassociationMap τ' π' κ' ρ' a') (ht : IsTensorMap τ τ' f g t)
    (hu : IsTensorMap κ κ' g h u) (hp : IsTensorMap π π' t h p) (hq : IsTensorMap ρ ρ' f u q) :
    a'.comp p = q.comp a := by
  have hρ : Function.Bijective ρ'.toStarAlgHom := hq.target
  have hκ : Function.Bijective κ.toStarAlgHom := hu.source
  refine homExt_three ht.source hp.source (fun z b x hz hb => hρ.1 ?_)
    (fun z b y hz hb => hρ.1 ?_) fun z c hz => hρ.1 ?_
  · have h₁ : ρ' (a' (p z)) = leftFactor _ (f x) :=
      ha'.1 (f x) (t b) (p z) (ht.1 b x hb) (hp.1 z b hz)
    have h₂ : ρ' (q (a z)) = leftFactor _ (f x) := hq.1 (a z) x (ha.1 x b z hb hz)
    exact h₁.trans h₂.symm
  · obtain ⟨d, hd⟩ := hκ.2 (leftFactor _ y)
    have h₁ : ρ' (a' (p z)) = rightFactor _ (u d) :=
      ha'.2 (g y) (t b) (p z) (u d) (ht.2 b y hb) (hp.1 z b hz) (hu.1 d y hd)
    have h₂ : ρ' (q (a z)) = rightFactor _ (u d) := hq.2 (a z) d (ha.2 y b z d hb hz hd)
    exact h₁.trans h₂.symm
  · obtain ⟨d, hd⟩ := hκ.2 (rightFactor _ c)
    have h₁ : ρ' (a' (p z)) = rightFactor _ (u d) :=
      ha'.3 (h c) (p z) (u d) (hp.2 z c hz) (hu.2 d c hd)
    have h₂ : ρ' (q (a z)) = rightFactor _ (u d) := hq.2 (a z) d (ha.3 c z d hz hd)
    exact h₁.trans h₂.symm

/-- **The hexagon.** From `(M ⊗ N) ⊗ O` to `N ⊗ (O ⊗ M)`: moving the brackets, exchanging `M`
with `N ⊗ O` and moving the brackets again is exchanging `M` with `N`, moving the brackets and
exchanging `M` with `O`. -/
theorem hexagon {Z X Y : VonNeumannAlgCat.{0}}
    {τ : NormalStarAlgHom T.alg (spatialTensor M.alg N.alg)}
    (hτ : Function.Bijective τ.toStarAlgHom)
    {π : NormalStarAlgHom P.alg (spatialTensor T.alg O.alg)}
    (hπ : Function.Bijective π.toStarAlgHom)
    {σ : NormalStarAlgHom U.alg (spatialTensor N.alg O.alg)}
    (hσ : Function.Bijective σ.toStarAlgHom)
    {π' : NormalStarAlgHom Q.alg (spatialTensor M.alg U.alg)}
    {ν : NormalStarAlgHom R.alg (spatialTensor U.alg M.alg)}
    {ω : NormalStarAlgHom S.alg (spatialTensor O.alg M.alg)}
    (hω : Function.Bijective ω.toStarAlgHom)
    {ρ : NormalStarAlgHom Z.alg (spatialTensor N.alg S.alg)}
    (hρ : Function.Bijective ρ.toStarAlgHom)
    {τ' : NormalStarAlgHom V.alg (spatialTensor N.alg M.alg)}
    {κ : NormalStarAlgHom W.alg (spatialTensor V.alg O.alg)}
    {ω' : NormalStarAlgHom X.alg (spatialTensor M.alg O.alg)}
    (hω' : Function.Bijective ω'.toStarAlgHom)
    {κ' : NormalStarAlgHom Y.alg (spatialTensor N.alg X.alg)}
    {a₁ : NormalStarAlgHom P.alg Q.alg} {c : NormalStarAlgHom Q.alg R.alg}
    {a₂ : NormalStarAlgHom R.alg Z.alg} {c₁ : NormalStarAlgHom T.alg V.alg}
    {b₁ : NormalStarAlgHom P.alg W.alg} {a₃ : NormalStarAlgHom W.alg Y.alg}
    {c₂ : NormalStarAlgHom X.alg S.alg} {b₂ : NormalStarAlgHom Y.alg Z.alg}
    (ha₁ : IsReassociationMap τ π σ π' a₁) (hc : IsExchangeMap π' ν c)
    (ha₂ : IsReassociationMap σ ν ω ρ a₂) (hc₁ : IsExchangeMap τ τ' c₁)
    (hb₁ : IsTensorMap π κ c₁ (NormalStarAlgHom.id O.alg) b₁)
    (ha₃ : IsReassociationMap τ' κ ω' κ' a₃) (hc₂ : IsExchangeMap ω' ω c₂)
    (hb₂ : IsTensorMap κ' ρ (NormalStarAlgHom.id N.alg) c₂ b₂) :
    a₂.comp (c.comp a₁) = b₂.comp (a₃.comp b₁) := by
  refine homExt_three hτ hπ (fun p a x hp ha => hρ.1 ?_) (fun p a y hp ha => hρ.1 ?_)
    fun p z hp => hρ.1 ?_
  · obtain ⟨b, hb⟩ := hω.2 (rightFactor _ x)
    obtain ⟨d, hd⟩ := hω'.2 (leftFactor _ x)
    have h₁ : ρ (a₂ (c (a₁ p))) = rightFactor _ b :=
      ha₂.3 x (c (a₁ p)) b (hc.1 (a₁ p) x (ha₁.1 x a p ha hp)) hb
    have h₂ : ρ (b₂ (a₃ (b₁ p))) = rightFactor _ (c₂ d) :=
      hb₂.2 (a₃ (b₁ p)) d (ha₃.2 x (c₁ a) (b₁ p) d (hc₁.1 a x ha) (hb₁.1 p a hp) hd)
    have h₃ : ω (c₂ d) = rightFactor _ x := hc₂.1 d x hd
    exact h₁.trans ((congrArg (rightFactor _) (hω.1 (hb.trans h₃.symm))).trans h₂.symm)
  · obtain ⟨b, hb⟩ := hσ.2 (leftFactor _ y)
    have h₁ : ρ (a₂ (c (a₁ p))) = leftFactor _ y :=
      ha₂.1 y b (c (a₁ p)) hb (hc.2 (a₁ p) b (ha₁.2 y a p b ha hp hb))
    have h₂ : ρ (b₂ (a₃ (b₁ p))) = leftFactor _ y :=
      hb₂.1 (a₃ (b₁ p)) y (ha₃.1 y (c₁ a) (b₁ p) (hc₁.2 a y ha) (hb₁.1 p a hp))
    exact h₁.trans h₂.symm
  · obtain ⟨b, hb⟩ := hσ.2 (rightFactor _ z)
    obtain ⟨e, he⟩ := hω.2 (leftFactor _ z)
    obtain ⟨d, hd⟩ := hω'.2 (rightFactor _ z)
    have h₁ : ρ (a₂ (c (a₁ p))) = rightFactor _ e :=
      ha₂.2 z b (c (a₁ p)) e hb (hc.2 (a₁ p) b (ha₁.3 z p b hp hb)) he
    have h₂ : ρ (b₂ (a₃ (b₁ p))) = rightFactor _ (c₂ d) :=
      hb₂.2 (a₃ (b₁ p)) d (ha₃.3 z (b₁ p) d (hb₁.2 p z hp) hd)
    have h₃ : ω (c₂ d) = leftFactor _ z := hc₂.2 d z hd
    exact h₁.trans ((congrArg (rightFactor _) (hω.1 (he.trans h₃.symm))).trans h₂.symm)

/-- **The pentagon.** The two ways from `((M ⊗ N) ⊗ O) ⊗ S` to `M ⊗ (N ⊗ (O ⊗ S))` agree. -/
theorem pentagon {X A B C D E : VonNeumannAlgCat.{0}}
    {τ : NormalStarAlgHom T.alg (spatialTensor M.alg N.alg)}
    (hτ : Function.Bijective τ.toStarAlgHom)
    {π : NormalStarAlgHom P.alg (spatialTensor T.alg O.alg)}
    (hπ : Function.Bijective π.toStarAlgHom)
    {π₄ : NormalStarAlgHom A.alg (spatialTensor P.alg S.alg)}
    (hπ₄ : Function.Bijective π₄.toStarAlgHom)
    {κ : NormalStarAlgHom U.alg (spatialTensor O.alg S.alg)}
    (hκ : Function.Bijective κ.toStarAlgHom)
    {τ₂ : NormalStarAlgHom B.alg (spatialTensor T.alg U.alg)}
    {ω : NormalStarAlgHom V.alg (spatialTensor N.alg U.alg)}
    (hω : Function.Bijective ω.toStarAlgHom)
    {γ : NormalStarAlgHom C.alg (spatialTensor M.alg V.alg)}
    (hγ : Function.Bijective γ.toStarAlgHom)
    {σ : NormalStarAlgHom W.alg (spatialTensor N.alg O.alg)}
    (hσ : Function.Bijective σ.toStarAlgHom)
    {π' : NormalStarAlgHom Q.alg (spatialTensor M.alg W.alg)}
    {η : NormalStarAlgHom D.alg (spatialTensor Q.alg S.alg)}
    {θ : NormalStarAlgHom X.alg (spatialTensor W.alg S.alg)}
    (hθ : Function.Bijective θ.toStarAlgHom)
    {η' : NormalStarAlgHom E.alg (spatialTensor M.alg X.alg)}
    {a₁ : NormalStarAlgHom A.alg B.alg} {a₂ : NormalStarAlgHom B.alg C.alg}
    {a₃ : NormalStarAlgHom P.alg Q.alg} {b₁ : NormalStarAlgHom A.alg D.alg}
    {a₄ : NormalStarAlgHom D.alg E.alg} {a₅ : NormalStarAlgHom X.alg V.alg}
    {b₂ : NormalStarAlgHom E.alg C.alg}
    (ha₁ : IsReassociationMap π π₄ κ τ₂ a₁) (ha₂ : IsReassociationMap τ τ₂ ω γ a₂)
    (ha₃ : IsReassociationMap τ π σ π' a₃)
    (hb₁ : IsTensorMap π₄ η a₃ (NormalStarAlgHom.id S.alg) b₁)
    (ha₄ : IsReassociationMap π' η θ η' a₄) (ha₅ : IsReassociationMap σ θ κ ω a₅)
    (hb₂ : IsTensorMap η' γ (NormalStarAlgHom.id M.alg) a₅ b₂) :
    a₂.comp a₁ = b₂.comp (a₄.comp b₁) := by
  obtain ⟨j, -, hj⟩ := π₄.exists_inverse hπ₄
  have hi : ∀ b, π₄ (j (leftFactor _ b)) = leftFactor _ b := fun b =>
    congrArg (fun f => f (leftFactor _ b)) hj
  refine homExt_factors hπ₄ (fun q p hq => ?_) fun q s hq => hγ.1 ?_
  · have h := homExt_three hτ hπ
      (Φ := (a₂.comp a₁).comp (j.comp (leftFactorHom P.alg S.alg)))
      (Ψ := (b₂.comp (a₄.comp b₁)).comp (j.comp (leftFactorHom P.alg S.alg)))
      (fun p a x hp ha => hγ.1 ?_) (fun p a y hp ha => hγ.1 ?_) fun p z hp => hγ.1 ?_
    · have h₁ : q = j (leftFactor _ p) := hπ₄.1 (hq.trans (hi p).symm)
      have h₂ : ((a₂.comp a₁).comp (j.comp (leftFactorHom P.alg S.alg))) p =
          ((b₂.comp (a₄.comp b₁)).comp (j.comp (leftFactorHom P.alg S.alg))) p :=
        congrArg (fun f : NormalStarAlgHom P.alg C.alg => f p) h
      rw [h₁]
      exact h₂
    · have h₁ : γ (a₂ (a₁ (j (leftFactor _ p)))) = leftFactor _ x :=
        ha₂.1 x a (a₁ (j (leftFactor _ p))) ha (ha₁.1 a p (j (leftFactor _ p)) hp (hi p))
      have h₂ : γ (b₂ (a₄ (b₁ (j (leftFactor _ p))))) = leftFactor _ x :=
        hb₂.1 (a₄ (b₁ (j (leftFactor _ p)))) x (ha₄.1 x (a₃ p) (b₁ (j (leftFactor _ p)))
          (ha₃.1 x a p ha hp) (hb₁.1 (j (leftFactor _ p)) p (hi p)))
      exact h₁.trans h₂.symm
    · obtain ⟨v, hv⟩ := hω.2 (leftFactor _ y)
      obtain ⟨b, hb⟩ := hσ.2 (leftFactor _ y)
      obtain ⟨d, hd⟩ := hθ.2 (leftFactor _ b)
      have h₁ : γ (a₂ (a₁ (j (leftFactor _ p)))) = rightFactor _ v :=
        ha₂.2 y a (a₁ (j (leftFactor _ p))) v ha (ha₁.1 a p (j (leftFactor _ p)) hp (hi p)) hv
      have h₂ : γ (b₂ (a₄ (b₁ (j (leftFactor _ p))))) = rightFactor _ (a₅ d) :=
        hb₂.2 (a₄ (b₁ (j (leftFactor _ p)))) d (ha₄.2 b (a₃ p) (b₁ (j (leftFactor _ p))) d
          (ha₃.2 y a p b ha hp hb) (hb₁.1 (j (leftFactor _ p)) p (hi p)) hd)
      have h₃ : ω (a₅ d) = leftFactor _ y := ha₅.1 y b d hb hd
      exact h₁.trans ((congrArg (rightFactor _) (hω.1 (hv.trans h₃.symm))).trans h₂.symm)
    · obtain ⟨u, hu⟩ := hκ.2 (leftFactor _ z)
      obtain ⟨v, hv⟩ := hω.2 (rightFactor _ u)
      obtain ⟨b, hb⟩ := hσ.2 (rightFactor _ z)
      obtain ⟨d, hd⟩ := hθ.2 (leftFactor _ b)
      have h₁ : γ (a₂ (a₁ (j (leftFactor _ p)))) = rightFactor _ v :=
        ha₂.3 u (a₁ (j (leftFactor _ p))) v (ha₁.2 z p (j (leftFactor _ p)) u hp (hi p) hu) hv
      have h₂ : γ (b₂ (a₄ (b₁ (j (leftFactor _ p))))) = rightFactor _ (a₅ d) :=
        hb₂.2 (a₄ (b₁ (j (leftFactor _ p)))) d (ha₄.2 b (a₃ p) (b₁ (j (leftFactor _ p))) d
          (ha₃.3 z p b hp hb) (hb₁.1 (j (leftFactor _ p)) p (hi p)) hd)
      have h₃ : ω (a₅ d) = rightFactor _ u := ha₅.2 z b d u hb hd hu
      exact h₁.trans ((congrArg (rightFactor _) (hω.1 (hv.trans h₃.symm))).trans h₂.symm)
  · obtain ⟨u, hu⟩ := hκ.2 (rightFactor _ s)
    obtain ⟨v, hv⟩ := hω.2 (rightFactor _ u)
    obtain ⟨d, hd⟩ := hθ.2 (rightFactor _ s)
    have h₁ : γ (a₂ (a₁ q)) = rightFactor _ v :=
      ha₂.3 u (a₁ q) v (ha₁.3 s q u hq hu) hv
    have h₂ : γ (b₂ (a₄ (b₁ q))) = rightFactor _ (a₅ d) :=
      hb₂.2 (a₄ (b₁ q)) d (ha₄.3 s (b₁ q) d (hb₁.2 q s hq) hd)
    have h₃ : ω (a₅ d) = rightFactor _ u := ha₅.3 s d u hd hu
    exact h₁.trans ((congrArg (rightFactor _) (hω.1 (hv.trans h₃.symm))).trans h₂.symm)

/-- **The triangle.** For a scalar middle factor `S`, removing it from `(M ⊗ S) ⊗ N` is moving the
brackets and removing it from `M ⊗ (S ⊗ N)`, there on the left, by an exchange first. -/
theorem triangle {X : VonNeumannAlgCat.{0}}
    {τ : NormalStarAlgHom T.alg (spatialTensor M.alg S.alg)}
    {π : NormalStarAlgHom P.alg (spatialTensor T.alg N.alg)}
    (hπ : Function.Bijective π.toStarAlgHom)
    {σ : NormalStarAlgHom U.alg (spatialTensor S.alg N.alg)}
    (hσ : Function.Bijective σ.toStarAlgHom)
    {π' : NormalStarAlgHom Q.alg (spatialTensor M.alg U.alg)}
    {σ' : NormalStarAlgHom V.alg (spatialTensor N.alg S.alg)}
    {ι : NormalStarAlgHom X.alg (spatialTensor M.alg N.alg)}
    (hι : Function.Bijective ι.toStarAlgHom)
    {a : NormalStarAlgHom P.alg Q.alg} {r : NormalStarAlgHom T.alg M.alg}
    {c : NormalStarAlgHom U.alg V.alg} {r' : NormalStarAlgHom V.alg N.alg}
    {b₁ : NormalStarAlgHom P.alg X.alg} {b₂ : NormalStarAlgHom Q.alg X.alg}
    (ha : IsReassociationMap τ π σ π' a) (hr : IsRightUnitMap τ r)
    (hb₁ : IsTensorMap π ι r (NormalStarAlgHom.id N.alg) b₁) (hc : IsExchangeMap σ σ' c)
    (hr' : IsRightUnitMap σ' r')
    (hb₂ : IsTensorMap π' ι (NormalStarAlgHom.id M.alg) (r'.comp c) b₂) :
    b₁ = b₂.comp a := by
  refine homExt_factors hπ (fun p t hp => hι.1 ?_) fun p y hp => hι.1 ?_
  · have hs : ∃ x, leftFactor _ x = τ t := surjective_leftFactorHom hr.scalar (τ t)
    obtain ⟨x, hx⟩ := hs
    have h₁ : ι (b₁ p) = leftFactor _ (r t) := hb₁.1 p t hp
    have h₂ : ι (b₂ (a p)) = leftFactor _ x := hb₂.1 (a p) x (ha.1 x t p hx.symm hp)
    exact h₁.trans ((congrArg (leftFactor _) (hr.left t x hx.symm)).trans h₂.symm)
  · obtain ⟨b, hb⟩ := hσ.2 (rightFactor _ y)
    have h₁ : ι (b₁ p) = rightFactor _ y := hb₁.2 p y hp
    have h₂ : ι (b₂ (a p)) = rightFactor _ (r' (c b)) := hb₂.2 (a p) b (ha.3 y p b hp hb)
    have h₃ : r' (c b) = y := hr'.left (c b) y (hc.2 b y hb)
    exact h₁.trans ((congrArg (rightFactor _) h₃.symm).trans h₂.symm)

end IsReassociationMap

end FieldTheoryResults.ConformalNets

end
