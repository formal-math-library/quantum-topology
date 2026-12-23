/-
The relation of the torus with two holes, from what the homeomorphisms do to three classes of paths.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.HalfTwistPaths
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Rigidity
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TwoHoledPaths

/-!
# The relation of the torus with two holes

Two homeomorphisms of a torus with two holes which fix the boundary have one mapping class if they
agree on three classes of paths.  So the relation among the twists, the half twist and the exchange
of the two pairs of pants follows from what they do to these classes.

## Main definitions

* `AdditionalLemmas.Lego.IsGluing.there`, `AdditionalLemmas.Lego.IsGluing.back`: the two crossings.
* `AdditionalLemmas.Lego.IsGluing.act`: homeomorphisms which fix the boundary, on classes of paths.

## Main results

* `AdditionalLemmas.Lego.IsGluing.mk_eq_mk`: three classes of paths decide.
* `AdditionalLemmas.Lego.IsGluing.mk_mul_eq`: the relation.
* `AdditionalLemmas.Lego.IsGluing.mapClass_halfTwist`: what the half twist does to the three classes.
-/

open Set Surface Surface.Planar StableMappingClass
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → classOf
open Path.Homotopic.Quotient (trans_assoc trans_symm symm_trans symm_trans_eq symm_symm_eq
  trans_symm_trans symm_trans_trans refl_trans trans_refl)
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas.Lego

open PantsPaths hiding mem_closedPants

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {X : ESurface (𝓡∂ 2) S} {D : Set (Set S)} {V : Set S}
  {f : Bool → ℂ → S}
  {k l : homeoGroup X.orientation (∅ : Set S)} {i j m : Bool}

namespace IsGluing

variable (hf : IsGluing X D V (!·) f)

/-- Through the right hole of the first pair of pants to the second one. -/
def there : Quotient (hf.map true outer) (hf.map false outer) :=
  crossing (hf.map true) (hf.map false) (hf.isNext true).right_eq

/-- Through the right hole of the second pair of pants to the first one. -/
def back : Quotient (hf.map false outer) (hf.map true outer) :=
  crossing (hf.map false) (hf.map true) (hf.isNext false).right_eq

/-- Homeomorphisms which fix the boundary act on the classes of paths between the lowest points of
the outer circles. -/
def act (k : homeoGroup X.orientation (∅ : Set S))
    (P : Quotient (hf.map i outer) (hf.map j outer)) :
    Quotient (hf.map i outer) (hf.map j outer) :=
  mapClass ((k : S ≃ₜ S) : C(S, S)) (k.2.2.1 _ (hf.outer_mem i _ norm_outer))
    (k.2.2.1 _ (hf.outer_mem j _ norm_outer)) P

variable {P : Quotient (hf.map i outer) (hf.map j outer)}
  {Q : Quotient (hf.map j outer) (hf.map m outer)}

theorem act_mul : hf.act (k * l) P = hf.act k (hf.act l P) :=
  (mapClass_mapClass ((l : S ≃ₜ S) : C(S, S)) ((k : S ≃ₜ S) : C(S, S)) _ _ _ _ _ _ P).symm

theorem act_one : hf.act 1 P = P :=
  mapClass_of_forall_eq _ (fun _ => rfl) P

theorem act_trans : hf.act k (P.trans Q) = (hf.act k P).trans (hf.act k Q) :=
  mapClass_trans _ _ _ _ P Q

theorem act_symm : hf.act k P.symm = (hf.act k P).symm :=
  mapClass_symm _ _ _ P

/-- **Three classes of paths decide** about the mapping class of a homeomorphism of a torus with two
holes which fixes the boundary. -/
theorem mk_eq_mk (hS : IsOfType S 1 2 0) (hu : hf.act k hf.there = hf.act l hf.there)
    (hv : hf.act k hf.back = hf.act l hf.back)
    (hr : hf.act k (rightTail (hf.map true)) = hf.act l (rightTail (hf.map true))) :
    HomeoMod.mk k = HomeoMod.mk l := by
  have := X.t2Space
  have := X.compactSpace
  have key : ∀ {i j : Bool} {P : Quotient (hf.map i outer) (hf.map j outer)},
      hf.act k P = hf.act l P →
        IsKept ((l⁻¹ * k : homeoGroup X.orientation (∅ : Set S)) : S ≃ₜ S) P :=
    fun {i j P} h => ⟨_, _, show hf.act (l⁻¹ * k) P = P by
      rw [act_mul, h, ← act_mul, inv_mul_cancel, act_one]⟩
  have h := mk_eq_one_of_keepsPaths hS (hf.keepsPaths (l⁻¹ * k).2.2.1 (by
    rintro (_ | _)
    exacts [key hv, key hu]) (key hr))
  simp only [HomeoMod.mk, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h ⊢
  exact (inv_mul_eq_one.1 h).symm

/-- The exchange of the two pairs of pants, on the three classes and the first outer circle. -/
theorem mapClass_exchange {τ : S ≃ₜ S} (hτ : ∀ i z, τ (hf.map i z) = hf.map (!i) z) :
    mapClass (τ : C(S, S)) (hτ true _) (hτ false _) hf.there = hf.back ∧
      mapClass (τ : C(S, S)) (hτ false _) (hτ true _) hf.back = hf.there ∧
      mapClass (τ : C(S, S)) (hτ true _) (hτ true _) (rightTail (hf.map true)) =
        hf.back.trans ((rim (hf.map true)).symm.trans
          ((rightTail (hf.map true)).trans hf.back.symm)) ∧
      mapClass (τ : C(S, S)) (hτ true _) (hτ true _) (rim (hf.map true)) = rim (hf.map false) :=
  IsNext.mapClass_exchange (hf.isNext true) (hf.isNext false) (hτ true) (hτ false)

variable {A B A' κ : homeoGroup X.orientation (∅ : Set S)} {σ τ : S ≃ₜ S}

/-- **The relation.**  Let `A` and `A'` be the twists about the right holes of the two pairs of
pants and `B` the twist about the closed seam, `τ` the exchange and `σ` the half twist which
exchanges the boundary circles off the torus around the first hole and the closed seam. -/
theorem mk_mul_eq (hS : IsOfType S 1 2 0)
    (A₁ : hf.act A hf.there = (rightTail (hf.map true)).symm.trans hf.there)
    (A₂ : hf.act A hf.back = hf.back)
    (A₃ : hf.act A (rightTail (hf.map true)) = rightTail (hf.map true))
    (B₁ : hf.act B hf.there = hf.there) (B₂ : hf.act B hf.back = hf.back)
    (B₃ : hf.act B (rightTail (hf.map true)) =
      (rightTail (hf.map true)).trans (hf.there.trans hf.back))
    (A₁' : hf.act A' hf.back = (rightTail (hf.map false)).symm.trans hf.back)
    (A₂' : hf.act A' hf.there = hf.there)
    (A₃' : hf.act A' (rightTail (hf.map true)) = rightTail (hf.map true))
    (hτ : ∀ i z, τ (hf.map i z) = hf.map (!i) z) (hκ : ∀ x, τ ((κ : S ≃ₜ S) x) = σ x)
    (hσ : ∀ i, σ (hf.map i outer) = hf.map (!i) outer)
    (σ₁ : mapClass (σ : C(S, S)) (hσ true) (hσ false) hf.there =
      hf.back.trans (hf.there.trans ((rim (hf.map false)).symm.trans hf.back)))
    (σ₂ : mapClass (σ : C(S, S)) (hσ false) (hσ true) hf.back =
      hf.back.symm.trans (rim (hf.map false)))
    (σ₃ : mapClass (σ : C(S, S)) (hσ true) (hσ true) (rightTail (hf.map true)) =
      hf.back.trans ((rightTail (hf.map true)).trans hf.back.symm)) :
    HomeoMod.mk (κ * (A * B * A)) = HomeoMod.mk (A * B * A * A⁻¹ * A') := by
  set r := rightTail (hf.map true)
  set R := rim (hf.map true)
  set Q := rim (hf.map false)
  -- the half twist followed by the exchange
  have hτ' : ∀ i, τ (hf.map (!i) outer) = hf.map i outer := fun i => by rw [hτ, Bool.not_not]
  have hττ : ∀ x, τ (τ x) = x := fun x => by
    obtain ⟨i, z, rfl⟩ := hf.isDouble.exists_eq x
    rw [hτ, hτ, Bool.not_not]
  have hκ' : ∀ {i j : Bool} (P : Quotient (hf.map i outer) (hf.map j outer)), hf.act κ P =
      mapClass (τ : C(S, S)) (hτ' i) (hτ' j) (mapClass (σ : C(S, S)) (hσ i) (hσ j) P) :=
    fun {i j} P => by
    have e : ((κ : S ≃ₜ S) : C(S, S)) = (τ : C(S, S)).comp (σ : C(S, S)) :=
      ContinuousMap.ext fun x => by
        show (κ : S ≃ₜ S) x = τ (σ x)
        rw [← hκ, hττ]
    rw [mapClass_mapClass _ _ _ _ _ _ (by simp [hσ, hτ']) (by simp [hσ, hτ'])]
    unfold act
    congr 1
  obtain ⟨τ₁, τ₂, τ₃, τ₄⟩ := hf.mapClass_exchange hτ
  have τ₅ : mapClass (τ : C(S, S)) (hτ false _) (hτ false _) Q = R :=
    mapClass_map _ (hτ false) _ _ _ _ _ _ _
  have κ₁ : hf.act κ hf.there =
      hf.there.trans (hf.back.trans (R.symm.trans hf.there)) := by
    rw [hκ', σ₁, mapClass_trans _ _ (hτ true _), mapClass_trans _ _ (hτ false _),
      mapClass_trans _ _ (hτ false _), mapClass_symm, τ₁, τ₂, τ₅]
  have κ₂ : hf.act κ hf.back = hf.there.symm.trans R := by
    rw [hκ', σ₂, mapClass_trans _ _ (hτ false _), mapClass_symm, τ₂, τ₅]
  have κ₃ : hf.act κ r = hf.there.trans ((hf.back.trans (R.symm.trans
      (r.trans hf.back.symm))).trans hf.there.symm) := by
    rw [hκ', σ₃, mapClass_trans _ _ (hτ true _), mapClass_trans _ _ (hτ true _), mapClass_symm,
      τ₂, τ₃]
  have hR : ∀ k, hf.act k R = R := fun k =>
    mapClass_eq_self _ (outerLoop.map (hf.map true).continuous) (fun t => k.2.2.1 _
      (hf.outer_mem true _ (by
        rw [outerLoop, arc_apply, zero_add, sub_zero, norm_mul, Complex.norm_exp_ofReal_mul_I,
          norm_outer, mul_one]))) _ _
  have hr : rightTail (hf.map false) =
      hf.back.trans (R.symm.trans (r.trans hf.back.symm)) := (hf.isNext false).rightTail_eq
  rw [mul_inv_cancel_right]
  refine hf.mk_eq_mk hS ?_ ?_ (show hf.act _ r = hf.act _ r from ?_) <;>
    simp only [act_mul, act_trans, act_symm, A₁, A₂, A₃, B₁, B₂, B₃, A₁', A₂', A₃', κ₁, κ₂, κ₃, hR,
      hr, symm_trans_eq, symm_symm_eq, trans_assoc, trans_symm_trans, symm_trans_trans, symm_trans,
      trans_refl]

/-- **The half twist on the three classes.**  Let `Ψ` be a pair of pants with the boundary circles
as holes and `Φ` one with both holes over the first curve, and let them have one outer circle.  The
half twist of `Ψ` keeps `Φ`. -/
theorem mapClass_halfTwist {Φ Ψ : C(closedPants, S)} (hl : Ψ left = hf.map true outer)
    (hr : Ψ right = hf.map false outer) (ho : Ψ outer = Φ outer) (hΦ : Φ left = Φ right)
    (u : hf.there = (mapClass Ψ hl ho (classOf leftOuter)).trans
      ((mapClass Φ rfl rfl (classOf rightOuter)).symm.trans
        ((mapClass Φ hΦ rfl (classOf leftOuter)).trans
          (mapClass Ψ hr ho (classOf rightOuter)).symm)))
    (v : hf.back = (mapClass Ψ hl hr (classOf leftRight)).symm)
    (r : rightTail (hf.map true) = (mapClass Ψ hl ho (classOf leftOuter)).trans
      ((rightTail Φ).trans (mapClass Ψ hl ho (classOf leftOuter)).symm))
    (R : mapClass Ψ hr hr (classOf rightLoop) = (rim (hf.map false)).symm)
    (hσ : ∀ i, σ (hf.map i outer) = hf.map (!i) outer) (hσΨ : ∀ z, σ (Ψ z) = Ψ (halfTwistMap z))
    (hσΦ : ∀ z, σ (Φ z) = Φ z) :
    mapClass (σ : C(S, S)) (hσ true) (hσ false) hf.there =
      hf.back.trans (hf.there.trans ((rim (hf.map false)).symm.trans hf.back)) ∧
    mapClass (σ : C(S, S)) (hσ false) (hσ true) hf.back =
      hf.back.symm.trans (rim (hf.map false)) ∧
    mapClass (σ : C(S, S)) (hσ true) (hσ true) (rightTail (hf.map true)) =
      hf.back.trans ((rightTail (hf.map true)).trans hf.back.symm) := by
  have hR : rim (hf.map false) = (mapClass Ψ hr hr (classOf rightLoop)).symm := by
    rw [R, symm_symm_eq]
  have hfix : σ (Φ outer) = Φ outer := hσΦ _
  -- the images of the seams of `Ψ`
  have key : ∀ {p q p' q' : closedPants} {x y x' y' : S} (hp : Ψ p = x) (hq : Ψ q = y)
      (hx : σ x = x') (hy : σ y = y') (hp' : halfTwistMap p = p') (hq' : halfTwistMap q = q')
      (hx' : Ψ p' = x') (hy' : Ψ q' = y') (P : Quotient p q),
      mapClass (σ : C(S, S)) hx hy (mapClass Ψ hp hq P) =
        mapClass Ψ hx' hy' (mapClass halfTwistMap hp' hq' P) := by
    intro p q p' q' x y x' y' hp hq hx hy hp' hq' hx' hy' P
    induction P using Path.Homotopic.Quotient.ind with | mk γ => ?_
    subst hp hq hx hy hp' hq'
    exact congrArg classOf (Path.ext (funext fun t => hσΨ _))
  have k₁ := key hl ho (hσ true) hfix halfTwistMap_left halfTwistMap_outer hr ho (classOf leftOuter)
  have k₂ := key hr ho (hσ false) hfix halfTwistMap_right halfTwistMap_outer hl ho
    (classOf rightOuter)
  have k₃ := key hl hr (hσ true) (hσ false) halfTwistMap_left halfTwistMap_right hr hl
    (classOf leftRight)
  rw [mapClass_halfTwist_leftOuter] at k₁
  rw [mapClass_halfTwist_rightOuter, mapClass_trans _ _ hl, mapClass_trans _ _ ho,
    mapClass_symm, mk_outerLoop, mapClass_trans _ _ hr, mapClass_trans _ _ hr,
    mapClass_trans _ _ ho, mapClass_trans _ _ hl, mapClass_trans _ _ hl, mapClass_symm,
    mapClass_symm] at k₂
  rw [mapClass_halfTwist_leftRight, mapClass_trans _ _ hr, mapClass_symm] at k₃
  have k₄ : mapClass Ψ hl ho (classOf leftOuter) =
      (mapClass Ψ hl hr (classOf leftRight)).trans (mapClass Ψ hr ho (classOf rightOuter)) := by
    rw [← mapClass_trans, mk_leftRight_trans]
  -- the torus is kept
  have hw : ∀ {p q : closedPants} {x y : S} (hp : Φ p = x) (hq : Φ q = y) (hx : σ x = x)
      (hy : σ y = y) (P : Quotient p q),
      mapClass (σ : C(S, S)) hx hy (mapClass Φ hp hq P) = mapClass Φ hp hq P := by
    intro p q x y hp hq hx hy P
    induction P using Path.Homotopic.Quotient.ind with | mk γ => ?_
    subst hp hq
    exact congrArg classOf (Path.ext (funext fun t => hσΦ _))
  refine ⟨?_, ?_, ?_⟩
  · rw [u, mapClass_trans _ _ hfix, mapClass_trans _ _ (hσΦ _), mapClass_trans _ _ hfix,
      mapClass_symm, mapClass_symm, hw, hw, k₁, k₂, v, hR, k₄]
    simp only [symm_trans_eq, symm_symm_eq, trans_assoc, trans_symm_trans, symm_trans_trans]
  · rw [v, mapClass_symm, k₃, hR]
    simp only [symm_trans_eq, symm_symm_eq]
  · rw [r, mapClass_trans _ _ hfix, mapClass_trans _ _ hfix, mapClass_symm, rightTail, hw, k₁, v,
      k₄]
    simp only [symm_trans_eq, symm_symm_eq, trans_assoc, symm_trans_trans, symm_trans, trans_refl]

end IsGluing

end AdditionalLemmas.Lego
