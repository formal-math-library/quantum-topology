import Canon.AlgebraicGeometry.Prestack.Conventions.DilatationLift

universe u

open CategoryTheory

namespace CategoryTheory.IsPullback

variable {C : Type*} [Category C] {P P' P'' X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z}
  {fst : P ⟶ X} {snd : P ⟶ Y} {fst' : P' ⟶ X} {snd' : P' ⟶ Y}
  {fst'' : P'' ⟶ X} {snd'' : P'' ⟶ Y}

/-- The isomorphisms between the tops of three pullback squares over one cospan compose: the
isomorphism from the first to the second followed by the one from the second to the third is the
one from the first to the third.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394 (the blow-up `Bl_V(Z)`; its gluing is not printed).
Catalogue: rt-def-affine-blow-up. -/
theorem isoIsPullback_hom_trans (h : IsPullback fst snd f g) (h' : IsPullback fst' snd' f g)
    (h'' : IsPullback fst'' snd'' f g) :
    (h.isoIsPullback _ _ h').hom ≫ (h'.isoIsPullback _ _ h'').hom =
      (h.isoIsPullback _ _ h'').hom :=
  h''.hom_ext (by simp) (by simp)

/-- The isomorphism from the top of a pullback square to itself is the identity.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem isoIsPullback_hom_self (h : IsPullback fst snd f g) :
    (h.isoIsPullback _ _ h).hom = 𝟙 P :=
  h.hom_ext (by simp) (by simp)

end CategoryTheory.IsPullback

namespace AlgebraicGeometry

open Ideal

variable {A : Type u} [CommRing A]

/-- The map `Proj ⨁ₙ (I·((A_a)_b)_c)ⁿ → Proj ⨁ₙ Iⁿ = Bl_{V(I)}(Spec A)`: the blow-up over
`D(abc)` restricted three times, `Proj ⨁ (I·((A_a)_b)_c)ⁿ → Proj ⨁ (I·(A_a)_b)ⁿ → Proj ⨁ (I·A_a)ⁿ →
Proj ⨁ Iⁿ`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394 (the blow-up `Bl_V(Z)`; its gluing is not printed).
Catalogue: rt-def-affine-blow-up. -/
noncomputable def reesBlowupAwayMap₃ (I : Ideal A) (a b c : A) :=
  reesBlowupAwayMap ((I.map (algebraMap A (Localization.Away a))).map
      (algebraMap (Localization.Away a) (Localization.Away (algebraMap A (Localization.Away a) b))))
      (algebraMap A (Localization.Away (algebraMap A (Localization.Away a) b)) c) ≫
    (reesBlowupAwayMap (I.map (algebraMap A (Localization.Away a)))
      (algebraMap A (Localization.Away a) b) ≫ reesBlowupAwayMap I a)

/-- **The blow-up over `D(abc)`.** The blow-up of `Spec ((A_a)_b)_c` along `V(I·((A_a)_b)_c)` is the
pullback of `Bl_{V(I)}(Spec A)` along `Spec ((A_a)_b)_c → Spec A`, by `reesBlowupAwayMap₃`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394 (the blow-up `Bl_V(Z)`; its locality on `Z` is not printed).
Catalogue: rt-def-affine-blow-up. -/
theorem isPullback_reesBlowupAwayMap₃ (I : Ideal A) (a b c : A) :
    IsPullback (reesBlowupAwayMap₃ I a b c) (reesBlowup _) (reesBlowup I)
      (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away
        (algebraMap A (Localization.Away (algebraMap A (Localization.Away a) b)) c))))) := by
  have := (isPullback_reesBlowupAwayMap
    (A := Localization.Away (algebraMap A (Localization.Away a) b))
    ((I.map (algebraMap A (Localization.Away a))).map
    (algebraMap (Localization.Away a) (Localization.Away (algebraMap A (Localization.Away a) b))))
    (algebraMap A (Localization.Away (algebraMap A (Localization.Away a) b)) c)).paste_horiz
    (isPullback_reesBlowupAwayMap_comp I a b)
  have hb : Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away
        (algebraMap A (Localization.Away a) b)) (Localization.Away
          (algebraMap A (Localization.Away (algebraMap A (Localization.Away a) b)) c)))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away
        (algebraMap A (Localization.Away a) b)))) =
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away
        (algebraMap A (Localization.Away (algebraMap A (Localization.Away a) b)) c)))) := by
    rw [← Spec.map_comp]
    congr 1
  rw [hb] at this
  exact this

/-- For `abc = ghk`, the `A`-algebra isomorphism `((A_g)_h)_k ≅ ((A_a)_b)_c`: both are the
localisation `A_{ghk}`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
noncomputable def awayAwayAwayAlgEquiv (g h k a b c : A) (e : a * b * c = g * h * k) :
    Localization.Away
        (algebraMap A (Localization.Away (algebraMap A (Localization.Away g) h)) k) ≃ₐ[A]
      Localization.Away
        (algebraMap A (Localization.Away (algebraMap A (Localization.Away a) b)) c) :=
  haveI : IsLocalization.Away (g * h * k) (Localization.Away
      (algebraMap A (Localization.Away (algebraMap A (Localization.Away a) b)) c)) := by
    rw [← e]
    infer_instance
  IsLocalization.algEquiv (Submonoid.powers (g * h * k))
    (Localization.Away
      (algebraMap A (Localization.Away (algebraMap A (Localization.Away g) h)) k))
    (Localization.Away
      (algebraMap A (Localization.Away (algebraMap A (Localization.Away a) b)) c))

/-- The square of `isPullback_reesBlowupAwayMap₃` read over `Spec ((A_g)_h)_k` through
`((A_g)_h)_k ≅ ((A_a)_b)_c` (`abc = ghk`): the blow-up over `D(abc)` is a pullback of
`Bl_{V(I)}(Spec A)` along the one map `Spec ((A_g)_h)_k → Spec A`, whatever the order of the
factors.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem isPullback_reesBlowupAwayMap₃_of_eq (I : Ideal A) (g h k a b c : A)
    (e : a * b * c = g * h * k) :
    IsPullback (reesBlowupAwayMap₃ I a b c)
      (reesBlowup _ ≫
        Spec.map (CommRingCat.ofHom
          (awayAwayAwayAlgEquiv g h k a b c e).toRingEquiv.toRingHom))
      (reesBlowup I) (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away
        (algebraMap A (Localization.Away (algebraMap A (Localization.Away g) h)) k))))) := by
  refine (isPullback_reesBlowupAwayMap₃ I a b c).of_iso (Iso.refl _) (Iso.refl _)
    (Scheme.Spec.mapIso (awayAwayAwayAlgEquiv g h k a b c e).toRingEquiv.toCommRingCatIso.op)
    (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp only [Iso.refl_hom, Category.id_comp]
    rfl
  · simp
  · simp only [Iso.refl_hom, Category.comp_id]
    change _ = Spec.map _ ≫ _
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact ((awayAwayAwayAlgEquiv g h k a b c e).commutes x).symm

/-- **The transition over `D(ghk)`.** For triples `(a, b, c)`, `(a', b', c')` with
`abc = a'b'c' = ghk` (two orderings of `(g, h, k)`), the isomorphism
`Proj ⨁ (I·((A_a)_b)_c)ⁿ ≅ Proj ⨁ (I·((A_{a'})_{b'})_{c'})ⁿ` of the two blow-ups over `D(ghk)`:
both are pullbacks of `Bl_{V(I)}(Spec A)` along `Spec ((A_g)_h)_k → Spec A`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394 (the blow-up `Bl_V(Z)`; its gluing is not printed).
Catalogue: rt-def-affine-blow-up. -/
noncomputable def reesBlowupTransition₃ (I : Ideal A) (g h k a b c a' b' c' : A)
    (e : a * b * c = g * h * k) (e' : a' * b' * c' = g * h * k) :=
  (isPullback_reesBlowupAwayMap₃_of_eq I g h k a b c e).isoIsPullback _ _
    (isPullback_reesBlowupAwayMap₃_of_eq I g h k a' b' c' e')

variable (I : Ideal A) (g h k : A)

/-- The transition over `D(ghk)` commutes with the maps to `Bl_{V(I)}(Spec A)`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
@[reassoc]
theorem reesBlowupTransition₃_hom_comp (a b c a' b' c' : A) (e : a * b * c = g * h * k)
    (e' : a' * b' * c' = g * h * k) :
    (reesBlowupTransition₃ I g h k a b c a' b' c' e e').hom ≫ reesBlowupAwayMap₃ I a' b' c' =
      reesBlowupAwayMap₃ I a b c :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

/-- The transition over `D(ghk)` lies over `Spec ((A_g)_h)_k`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
@[reassoc]
theorem reesBlowupTransition₃_hom_reesBlowup (a b c a' b' c' : A) (e : a * b * c = g * h * k)
    (e' : a' * b' * c' = g * h * k) :
    (reesBlowupTransition₃ I g h k a b c a' b' c' e e').hom ≫
        (reesBlowup (((I.map (algebraMap A (Localization.Away a'))).map
          (algebraMap (Localization.Away a')
            (Localization.Away (algebraMap A (Localization.Away a') b')))).map
          (algebraMap (Localization.Away (algebraMap A (Localization.Away a') b'))
            (Localization.Away (algebraMap A
              (Localization.Away (algebraMap A (Localization.Away a') b')) c')))) ≫
          Spec.map (CommRingCat.ofHom (R := Localization.Away
              (algebraMap A (Localization.Away (algebraMap A (Localization.Away g) h)) k))
            (awayAwayAwayAlgEquiv g h k a' b' c' e').toRingEquiv.toRingHom)) =
      reesBlowup (((I.map (algebraMap A (Localization.Away a))).map
          (algebraMap (Localization.Away a)
            (Localization.Away (algebraMap A (Localization.Away a) b)))).map
          (algebraMap (Localization.Away (algebraMap A (Localization.Away a) b))
            (Localization.Away (algebraMap A
              (Localization.Away (algebraMap A (Localization.Away a) b)) c)))) ≫
        Spec.map (CommRingCat.ofHom (R := Localization.Away
            (algebraMap A (Localization.Away (algebraMap A (Localization.Away g) h)) k))
          (awayAwayAwayAlgEquiv g h k a b c e).toRingEquiv.toRingHom) :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

/-- **The cocycle condition over `D(ghk)`.** The transitions compose: from `(a, b, c)` to
`(a', b', c')` and on to `(a'', b'', c'')` is from `(a, b, c)` to `(a'', b'', c'')`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394 (the blow-up `Bl_V(Z)`; its gluing is not printed).
Catalogue: rt-def-affine-blow-up. -/
@[reassoc]
theorem reesBlowupTransition₃_trans(a b c a' b' c' a'' b'' c'' : A)
    (e : a * b * c = g * h * k) (e' : a' * b' * c' = g * h * k)
    (e'' : a'' * b'' * c'' = g * h * k) :
    (reesBlowupTransition₃ I g h k a b c a' b' c' e e').hom ≫
        (reesBlowupTransition₃ I g h k a' b' c' a'' b'' c'' e' e'').hom =
      (reesBlowupTransition₃ I g h k a b c a'' b'' c'' e e'').hom :=
  IsPullback.isoIsPullback_hom_trans _ _ _

/-- The transition of a triple to itself is the identity.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem reesBlowupTransition₃_self (a b c : A) (e : a * b * c = g * h * k) :
    (reesBlowupTransition₃ I g h k a b c a b c e e).hom = 𝟙 _ :=
  IsPullback.isoIsPullback_hom_self _

omit I g h k in
/-- Two ring maps out of `(A_a)_b` that agree with the structure map of an `A`-algebra `B` on `A`
are equal.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem awayAway_ringHom_ext (a b : A) {B : Type u} [CommRing B] [Algebra A B]
    {φ ψ : Localization.Away (algebraMap A (Localization.Away a) b) →+* B}
    (hφ : ∀ x, φ (algebraMap A _ x) = algebraMap A B x)
    (hψ : ∀ x, ψ (algebraMap A _ x) = algebraMap A B x) : φ = ψ :=
  IsLocalization.ringHom_ext (Submonoid.powers (a * b)) (RingHom.ext fun x => by simp [hφ, hψ])

omit I in
/-- The ring maps behind the restriction of the twofold transition over `D(ab)` to `D(c)`: the
map `(A_a)_b ≅ (A_b)_a → ((A_b)_a)_c` is `(A_a)_b → ((A_a)_b)_c ≅ ((A_g)_h)_k ≅ ((A_b)_a)_c`
(`abc = bac = ghk`).

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem algebraMap_comp_awayAwayAlgEquiv (a b c : A) (e : a * b * c = g * h * k)
    (e' : b * a * c = g * h * k) :
    (algebraMap (Localization.Away (algebraMap A (Localization.Away b) a))
        (Localization.Away (algebraMap A
          (Localization.Away (algebraMap A (Localization.Away b) a)) c))).comp
      (awayAwayAlgEquiv a b).toRingEquiv.toRingHom =
    (awayAwayAwayAlgEquiv g h k b a c e').toRingEquiv.toRingHom.comp
      ((awayAwayAwayAlgEquiv g h k a b c e).symm.toRingEquiv.toRingHom.comp
        (algebraMap (Localization.Away (algebraMap A (Localization.Away a) b))
          (Localization.Away (algebraMap A
            (Localization.Away (algebraMap A (Localization.Away a) b)) c)))) := by
  refine awayAway_ringHom_ext a b (B := Localization.Away (algebraMap A
    (Localization.Away (algebraMap A (Localization.Away b) a)) c)) (fun x => ?_) (fun x => ?_)
  · simp [← IsScalarTower.algebraMap_apply]
  · simp [← IsScalarTower.algebraMap_apply]

/-- The blow-up over `D(bac)` mapped to `Spec (A_a)_b` through the blow-up over `D(ba)` and
`(A_a)_b ≅ (A_b)_a` is its map to `Spec ((A_g)_h)_k` followed by
`Spec ((A_g)_h)_k ≅ Spec ((A_a)_b)_c → Spec (A_a)_b` (`abc = bac = ghk`).

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem reesBlowupAwayMap_reesBlowup_swap (a b c : A) (e : a * b * c = g * h * k)
    (e' : b * a * c = g * h * k) :
    reesBlowupAwayMap ((I.map (algebraMap A (Localization.Away b))).map
          (algebraMap (Localization.Away b)
            (Localization.Away (algebraMap A (Localization.Away b) a))))
          (algebraMap A (Localization.Away (algebraMap A (Localization.Away b) a)) c) ≫
      reesBlowup ((I.map (algebraMap A (Localization.Away b))).map
        (algebraMap (Localization.Away b)
          (Localization.Away (algebraMap A (Localization.Away b) a)))) ≫
      Spec.map (CommRingCat.ofHom (awayAwayAlgEquiv a b).toRingEquiv.toRingHom) =
    reesBlowup (((I.map (algebraMap A (Localization.Away b))).map
          (algebraMap (Localization.Away b)
            (Localization.Away (algebraMap A (Localization.Away b) a)))).map
          (algebraMap (Localization.Away (algebraMap A (Localization.Away b) a))
            (Localization.Away (algebraMap A
              (Localization.Away (algebraMap A (Localization.Away b) a)) c)))) ≫
      Spec.map (CommRingCat.ofHom (R := Localization.Away
            (algebraMap A (Localization.Away (algebraMap A (Localization.Away g) h)) k))
          (awayAwayAwayAlgEquiv g h k b a c e').toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom
        ((awayAwayAwayAlgEquiv g h k a b c e).symm.toRingEquiv.toRingHom.comp
          (algebraMap (Localization.Away (algebraMap A (Localization.Away a) b))
            (Localization.Away (algebraMap A
              (Localization.Away (algebraMap A (Localization.Away a) b)) c))))) := by
  rw [reassoc_of% (isPullback_reesBlowupAwayMap
      (A := Localization.Away (algebraMap A (Localization.Away b) a))
      ((I.map (algebraMap A (Localization.Away b))).map (algebraMap (Localization.Away b)
        (Localization.Away (algebraMap A (Localization.Away b) a))))
      (algebraMap A (Localization.Away (algebraMap A (Localization.Away b) a)) c)).w]
  congr 1
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 1
  exact algebraMap_comp_awayAwayAlgEquiv g h k a b c e e'

/-- The blow-up over `D(abc)` mapped to `Spec (A_a)_b` through the blow-up over `D(ab)` is its map
to `Spec ((A_g)_h)_k` followed by `Spec ((A_g)_h)_k ≅ Spec ((A_a)_b)_c → Spec (A_a)_b`
(`abc = ghk`).

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem reesBlowupAwayMap_reesBlowup_self (a b c : A) (e : a * b * c = g * h * k) :
    reesBlowupAwayMap ((I.map (algebraMap A (Localization.Away a))).map
          (algebraMap (Localization.Away a)
            (Localization.Away (algebraMap A (Localization.Away a) b))))
          (algebraMap A (Localization.Away (algebraMap A (Localization.Away a) b)) c) ≫
      reesBlowup ((I.map (algebraMap A (Localization.Away a))).map
        (algebraMap (Localization.Away a)
          (Localization.Away (algebraMap A (Localization.Away a) b)))) =
    reesBlowup (((I.map (algebraMap A (Localization.Away a))).map
          (algebraMap (Localization.Away a)
            (Localization.Away (algebraMap A (Localization.Away a) b)))).map
          (algebraMap (Localization.Away (algebraMap A (Localization.Away a) b))
            (Localization.Away (algebraMap A
              (Localization.Away (algebraMap A (Localization.Away a) b)) c)))) ≫
      Spec.map (CommRingCat.ofHom (R := Localization.Away
            (algebraMap A (Localization.Away (algebraMap A (Localization.Away g) h)) k))
          (awayAwayAwayAlgEquiv g h k a b c e).toRingEquiv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom
        ((awayAwayAwayAlgEquiv g h k a b c e).symm.toRingEquiv.toRingHom.comp
          (algebraMap (Localization.Away (algebraMap A (Localization.Away a) b))
            (Localization.Away (algebraMap A
              (Localization.Away (algebraMap A (Localization.Away a) b)) c))))) := by
  rw [(isPullback_reesBlowupAwayMap
      (A := Localization.Away (algebraMap A (Localization.Away a) b))
      ((I.map (algebraMap A (Localization.Away a))).map (algebraMap (Localization.Away a)
        (Localization.Away (algebraMap A (Localization.Away a) b))))
      (algebraMap A (Localization.Away (algebraMap A (Localization.Away a) b)) c)).w]
  congr 1
  rw [← Spec.map_comp]
  congr 1
  rw [← CommRingCat.ofHom_comp]
  congr 1
  ext x
  simp

/-- **The link with the twofold datum.** The transition `(a, b, c) → (b, a, c)` over `D(ghk)`
(`abc = bac = ghk`) is the restriction to `D(c)` of the transition `reesBlowupTransition I a b`
over `D(ab)`: it commutes with the restriction maps
`Proj ⨁ (I·((A_a)_b)_c)ⁿ → Proj ⨁ (I·(A_a)_b)ⁿ` and `Proj ⨁ (I·((A_b)_a)_c)ⁿ → Proj ⨁ (I·(A_b)_a)ⁿ`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394 (the blow-up `Bl_V(Z)`; its gluing is not printed).
Catalogue: rt-def-affine-blow-up. -/
theorem reesBlowupTransition₃_hom_reesBlowupAwayMap (a b c : A) (e : a * b * c = g * h * k)
    (e' : b * a * c = g * h * k) :
    (reesBlowupTransition₃ I g h k a b c b a c e e').hom ≫
        reesBlowupAwayMap ((I.map (algebraMap A (Localization.Away b))).map
          (algebraMap (Localization.Away b)
            (Localization.Away (algebraMap A (Localization.Away b) a))))
          (algebraMap A (Localization.Away (algebraMap A (Localization.Away b) a)) c) =
      reesBlowupAwayMap ((I.map (algebraMap A (Localization.Away a))).map
          (algebraMap (Localization.Away a)
            (Localization.Away (algebraMap A (Localization.Away a) b))))
          (algebraMap A (Localization.Away (algebraMap A (Localization.Away a) b)) c) ≫
        (reesBlowupTransition I a b).hom := by
  refine (isPullback_reesBlowupAwayMap_comp_swap I a b).hom_ext ?_ ?_
  · exact (reesBlowupTransition₃_hom_comp I g h k a b c b a c e e').trans
      (congrArg (fun t => _ ≫ t) (reesBlowupTransition_hom_comp I a b).symm)
  · refine ((Category.assoc _ _ _).trans ((congrArg (fun t => _ ≫ t)
      (reesBlowupAwayMap_reesBlowup_swap I g h k a b c e e')).trans
      ((reesBlowupTransition₃_hom_reesBlowup_assoc I g h k a b c b a c e e' _).trans
        (reesBlowupAwayMap_reesBlowup_self I g h k a b c e).symm))).trans ?_
    exact ((Category.assoc _ _ _).trans
      (congrArg (fun t => _ ≫ t) (reesBlowupTransition_hom_reesBlowup I a b))).symm

/-- **The cocycle condition of the twofold transitions over `D(ghk)`.** Around the loop
`(g, h, k) → (h, g, k) → (h, k, g) → (k, h, g) → (k, g, h) → (g, k, h) → (g, h, k)` the
transitions compose to the identity. The first, third and fifth steps are the restrictions of
`reesBlowupTransition I g h`, `reesBlowupTransition I h k`, `reesBlowupTransition I k g` to
`D(k)`, `D(g)`, `D(h)` (`reesBlowupTransition₃_hom_reesBlowupAwayMap`); the second, fourth and
sixth identify the two presentations of one triple overlap (the last two factors exchanged).

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §E.12.4, pdf p. 394 (the blow-up `Bl_V(Z)`; its gluing is not printed).
Catalogue: rt-def-affine-blow-up. -/
theorem reesBlowupTransition₃_cocycle :
    (reesBlowupTransition₃ I g h k g h k h g k rfl (by ring)).hom ≫
      (reesBlowupTransition₃ I g h k h g k h k g (by ring) (by ring)).hom ≫
      (reesBlowupTransition₃ I g h k h k g k h g (by ring) (by ring)).hom ≫
      (reesBlowupTransition₃ I g h k k h g k g h (by ring) (by ring)).hom ≫
      (reesBlowupTransition₃ I g h k k g h g k h (by ring) (by ring)).hom ≫
      (reesBlowupTransition₃ I g h k g k h g h k (by ring) rfl).hom = 𝟙 _ := by
  have e₁ : h * g * k = g * h * k := by ring
  have e₂ : h * k * g = g * h * k := by ring
  have e₃ : k * h * g = g * h * k := by ring
  have e₄ : k * g * h = g * h * k := by ring
  have e₅ : g * k * h = g * h * k := by ring
  refine (reesBlowupTransition₃_trans_assoc I g h k g h k h g k h k g rfl e₁ e₂ _).trans ?_
  refine (reesBlowupTransition₃_trans_assoc I g h k g h k h k g k h g rfl e₂ e₃ _).trans ?_
  refine (reesBlowupTransition₃_trans_assoc I g h k g h k k h g k g h rfl e₃ e₄ _).trans ?_
  refine (reesBlowupTransition₃_trans_assoc I g h k g h k k g h g k h rfl e₄ e₅ _).trans ?_
  refine (reesBlowupTransition₃_trans I g h k g h k g k h g h k rfl e₅ rfl).trans ?_
  exact reesBlowupTransition₃_self I g h k g h k rfl

section Global

variable (f : A)

omit g h k in
/-- For a scheme `W` and a map `ψ : W → Spec A[I/f]` over a map `W → Spec A` given on global
sections by `φ : A → Γ(W, O_W)`, the ring map `A[I/f] → Γ(W, O_W)` of `ψ` extends `φ`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem appTop_comp_algebraMap_dilatation (W : Scheme.{u}) (φ : A →+* Γ(W, ⊤))
    (ψ : W ⟶ Spec (CommRingCat.of (I.dilatation f)))
    (hψ : ψ ≫ affineBlowup I f = W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) :
    ((Scheme.ΓSpecIso (CommRingCat.of (I.dilatation f))).inv ≫ ψ.appTop).hom.comp
      (algebraMap A (I.dilatation f)) = φ := by
  have h := congrArg (fun t => (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ t.appTop) hψ
  simp only [Scheme.Hom.comp_appTop] at h
  change (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap A (I.dilatation f)))).appTop ≫ ψ.appTop = _ at h
  rw [← Scheme.ΓSpecIso_inv_naturality_assoc, ← Scheme.ΓSpecIso_inv_naturality_assoc,
    Scheme.toSpecΓ_appTop, Iso.inv_hom_id, Category.comp_id] at h
  exact congrArg CommRingCat.Hom.hom h

omit g h k in
/-- **Lemma E.12.7 for an arbitrary scheme `W` over `Z = Spec A`, through global sections.** Let
`W` be a scheme and `φ : A → Γ(W, O_W)` (the map `W → Spec A`), such that the image of `f` is a
non-zero-divisor of `Γ(W, O_W)` and `I·Γ(W, O_W) ⊆ f·Γ(W, O_W)`. Then `W → Spec A` lifts through
`affineBlowup I f : Spec A[I/f] → Spec A`, uniquely. The print's conditions are local on `W`
(`W` `E`-regular; the print's map `W → Z` (there written `f`; not the element `f` here) sends `W_E`
into `V`); for affine `W` they are these; that the local
conditions give the global ones for every `W` is not proved here; the step from local to global
is proved on affine opens in `Canon.AlgebraicGeometry.Prestack.Conventions.BlowupGlue`.

See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, Lemma E.12.7, pdf p. 394.
Catalogue: rt-def-affine-blow-up. -/
theorem existsUnique_comp_affineBlowup_of_Γ (W : Scheme.{u}) (φ : A →+* Γ(W, ⊤))
    (hf : φ f ∈ nonZeroDivisors Γ(W, ⊤)) (hI : I.map φ ≤ Ideal.span {φ f}) :
    ∃! ψ : W ⟶ Spec (CommRingCat.of (I.dilatation f)),
      ψ ≫ affineBlowup I f = W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) := by
  have hex : (W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (I.dilatationLift f φ hf hI))) ≫
      affineBlowup I f = W.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) := by
    change (_ ≫ Spec.map _) ≫ Spec.map _ = _
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      I.dilatationLift_comp_algebraMap]
  refine ⟨_, hex, fun ψ hψ => ?_⟩
  apply ext_to_Spec
  have h1 := appTop_comp_algebraMap_dilatation I f W φ ψ hψ
  have h2 := appTop_comp_algebraMap_dilatation I f W φ _ hex
  ext1
  refine I.dilatation_ringHom_ext f ?_ (h1.trans h2.symm)
  have h3 := RingHom.congr_fun h1 f
  rw [RingHom.comp_apply] at h3
  exact h3 ▸ hf

end Global

end AlgebraicGeometry
