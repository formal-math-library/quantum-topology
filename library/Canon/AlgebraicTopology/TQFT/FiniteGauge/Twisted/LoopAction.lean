import Canon.AlgebraicTopology.TQFT.FiniteGauge.Twisted

noncomputable section

namespace HomotopyGaugeTheory

variable {C X Y : Type*} [TopologicalSpace C] [TopologicalSpace X] [TopologicalSpace Y]

/-- The point `(γ, x, *)` of the homotopy fibre `F` of `c` over `p`, for a point `x` of the apex
and a path `γ` in `X × Y` from `c x` to `p`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def hofibMk (c : C(C, X × Y)) (p : X × Y) (x : C) (γ : Path (c x) p) : hofib c p :=
  ⟨(γ.toContinuousMap, x, ()), γ.source, γ.target⟩

/-- The structural action of `Ω(X × Y) = ΩX × ΩY` on the homotopy fibre `F` of `c` over `p`: a
loop `ℓ` at `p` sends `(γ, x, *)` to `(γ · ℓ, x, *)`, the path run first and the loop after it.
It is an action only up to homotopy (concatenation is associative and unital up to homotopy).

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def hofibLoopAct (c : C(C, X × Y)) (p : X × Y) (F : hofib c p) (ℓ : Path p p) : hofib c p :=
  hofibMk c p F.1.2.1 ((⟨F.1.1, F.2.1, F.2.2⟩ : Path (c F.1.2.1) p).trans ℓ)

/-- The action of loops on the homotopy fibre is jointly continuous in the point and the loop.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem continuous_hofibLoopAct (c : C(C, X × Y)) (p : X × Y) :
    Continuous fun q : hofib c p × Path p p => hofibLoopAct c p q.1 q.2 := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact Path.trans_continuous_family
      (fun q : hofib c p × Path p p => (⟨q.1.1.1, q.1.2.1, q.1.2.2⟩ : Path (c q.1.1.2.1) p))
      (continuous_eval.comp ((continuous_fst.comp (continuous_subtype_val.comp
        (continuous_fst.comp continuous_fst))).prodMk continuous_snd))
      (fun q : hofib c p × Path p p => q.2)
      (Path.continuous_uncurry_iff.mpr continuous_snd)
  · exact (continuous_fst.comp continuous_snd).comp
      (continuous_subtype_val.comp continuous_fst) |>.prodMk continuous_const

/-- Homotopic paths (rel end points) from `c x` to `p` give points of the homotopy fibre in the
same path component.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem joined_hofibMk (c : C(C, X × Y)) (p : X × Y) (x : C) {γ γ' : Path (c x) p}
    (h : γ.Homotopic γ') : Joined (hofibMk c p x γ) (hofibMk c p x γ') := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨fun s => hofibMk c p x (H.eval s), ?_⟩, ?_, ?_⟩⟩
  · exact Continuous.subtype_mk
      (Continuous.prodMk H.toContinuousMap.curry.continuous continuous_const) _
  · simp [H.eval_zero]
  · simp [H.eval_one]

/-- Homotopic loops act alike on path components of the homotopy fibre.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem joined_hofibLoopAct_of_homotopic (c : C(C, X × Y)) (p : X × Y) (F : hofib c p)
    {ℓ ℓ' : Path p p} (h : ℓ.Homotopic ℓ') :
    Joined (hofibLoopAct c p F ℓ) (hofibLoopAct c p F ℓ') :=
  joined_hofibMk c p _ (Path.Homotopic.hcomp (Path.Homotopic.refl _) h)

/-- Points in one path component of the homotopy fibre stay in one path component under a loop.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem joined_hofibLoopAct_of_joined (c : C(C, X × Y)) (p : X × Y) {F F' : hofib c p}
    (h : Joined F F') (ℓ : Path p p) : Joined (hofibLoopAct c p F ℓ) (hofibLoopAct c p F' ℓ) :=
  h.map ((continuous_hofibLoopAct c p).comp (continuous_id.prodMk continuous_const))

/-- The constant loop acts trivially, up to homotopy: `F · refl` lies in the path component of
`F`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibLoopAct_refl (c : C(C, X × Y)) (p : X × Y) (F : hofib c p) :
    Joined (hofibLoopAct c p F (Path.refl p)) F :=
  joined_hofibMk c p F.1.2.1 ⟨Path.Homotopy.transRefl _⟩

/-- Acting by `ℓ` and then by `ℓ'` is acting by `ℓ · ℓ'`, up to homotopy.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibLoopAct_trans (c : C(C, X × Y)) (p : X × Y) (F : hofib c p) (ℓ ℓ' : Path p p) :
    Joined (hofibLoopAct c p (hofibLoopAct c p F ℓ) ℓ') (hofibLoopAct c p F (ℓ.trans ℓ')) :=
  joined_hofibMk c p F.1.2.1 ⟨Path.Homotopy.transAssoc _ _ _⟩

/-- Acting by `ℓ` and then by its reverse returns to the path component of `F`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibLoopAct_symm (c : C(C, X × Y)) (p : X × Y) (F : hofib c p) (ℓ : Path p p) :
    Joined (hofibLoopAct c p (hofibLoopAct c p F ℓ) ℓ.symm) F :=
  (hofibLoopAct_trans c p F ℓ ℓ.symm).trans
    ((joined_hofibLoopAct_of_homotopic c p F
      (Path.Homotopic.symm ⟨Path.Homotopy.reflTransSymm ℓ⟩)).trans (hofibLoopAct_refl c p F))

/-- The action of `π₁(X × Y, p)` on the path components `π₀ F` of the homotopy fibre, induced by
the loop action: the class of a loop `ℓ` sends the component of `(γ, x, *)` to that of
`(γ · ℓ, x, *)`. In Mathlib's order of multiplication (`a * b` runs `b` first) this is a left
action. It is the shadow on `π₀` of the `ΩX × ΩY` action (the `n = 2` case of the printed
bimodule, `R_0(F)` the functions on `π₀ F`); it is not the bimodule structure itself.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
abbrev hofibComponentAction (c : C(C, X × Y)) (p : X × Y) :
    MulAction (FundamentalGroup (X × Y) p) (ZerothHomotopy (hofib c p)) where
  smul g q := Quotient.liftOn₂ q (FundamentalGroup.toPath g)
    (fun F ℓ => (⟦hofibLoopAct c p F ℓ⟧ : ZerothHomotopy (hofib c p)))
    (fun _ _ _ ℓ' hF hℓ => Quotient.sound
      ((joined_hofibLoopAct_of_joined c p hF _).trans
        (joined_hofibLoopAct_of_homotopic c p _ (ℓ' := ℓ') hℓ)))
  one_smul q := Quotient.inductionOn q fun F => Quotient.sound (hofibLoopAct_refl c p F)
  mul_smul a b q := by
    change Quotient.liftOn₂ q (Path.Homotopic.Quotient.trans (FundamentalGroup.toPath b)
      (FundamentalGroup.toPath a)) _ _ =
        Quotient.liftOn₂ (Quotient.liftOn₂ q (FundamentalGroup.toPath b) _ _)
          (FundamentalGroup.toPath a) _ _
    generalize FundamentalGroup.toPath a = A
    generalize FundamentalGroup.toPath b = B
    induction q using Quotient.inductionOn
    induction A using Quotient.inductionOn
    induction B using Quotient.inductionOn
    exact Quotient.sound (hofibLoopAct_trans c p _ _ _).symm

end HomotopyGaugeTheory
