import Canon.AlgebraicTopology.TQFT.FiniteGauge.Twisted.LoopAction.SumTwo.Bimodule

noncomputable section

namespace HomotopyGaugeTheory

open GroupoidRing

variable {C X Y : Type*} [TopologicalSpace C] [TopologicalSpace X] [TopologicalSpace Y]

section Bimodule

variable (K : Type*) [CommRing K]

/-- `Sum_2(C)` for a correspondence `c : C → X × Y` of spaces with any number of path components:
the direct sum, over pairs `q = (c_X, c_Y)` of path components of `X` and `Y`, of the free module
`K[π₀ F_q]` on the path components of the homotopy fibre `F_q` of `c` over the chosen base points
`(x_{c_X}, y_{c_Y})`. On each summand `K[π₀ F_q]` is the printed `R_0(F)` (finitely supported), and
is the balanced product `R_1(X) ⊗_{R_1(C_i)} R_1(Y)` on each path component of the apex
(`sumTwoSigmaEquiv`, `sumTwoPieceEquiv`). The case `n = 2` only.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33, with footnote 21, pdf p. 32.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
abbrev SumTwoAssembly (c : C(C, X × Y)) : Type _ :=
  Π₀ q : ZerothHomotopy X × ZerothHomotopy Y,
    MonoidAlgebra K (ZerothHomotopy (hofib c (basepoint q.1, basepoint q.2)))

/-- The left action of the standing `R_1(X) = Π_{c_X} K[π₁(X, x_{c_X})]` on `Sum_2(C)`: on the
summand of `q = (c_X, c_Y)`, the factor of `c_X` acts by `hofibFinsuppLeft`, a loop `ℓ` of `X`
sending the basis element of a component `z` of `F_q` to that of `(ℓ, 1) · z`. Part of the
printed `(R_1(X), R_1(Y))`-bimodule structure of `Sum_2(C)`, induced by the `ΩX × ΩY` action.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def sumTwoLeft (c : C(C, X × Y)) : GroupoidAlgebra K X →ₐ[K] Module.End K (SumTwoAssembly K c) where
  toFun a := DFinsupp.mapRange.linearMap fun q =>
    hofibFinsuppLeft K c (basepoint q.1, basepoint q.2) (a q.1)
  map_one' := by
    refine LinearMap.ext fun v => DFinsupp.ext fun q => ?_
    simp
  map_mul' a b := by
    refine LinearMap.ext fun v => DFinsupp.ext fun q => ?_
    simp
  map_zero' := by
    refine LinearMap.ext fun v => DFinsupp.ext fun q => ?_
    simp
  map_add' a b := by
    refine LinearMap.ext fun v => DFinsupp.ext fun q => ?_
    simp
  commutes' r := by
    refine LinearMap.ext fun v => DFinsupp.ext fun q => ?_
    simp [Algebra.algebraMap_eq_smul_one]

/-- The right action of the standing `R_1(Y) = Π_{c_Y} K[π₁(Y, y_{c_Y})]` on `Sum_2(C)`, an
algebra map into the opposite of the endomorphisms: on the summand of `q = (c_X, c_Y)`, the factor
of `c_Y` acts by `hofibFinsuppRight`, a loop `m` of `Y` sending the basis element of a component
`z` of `F_q` to that of `(1, m⁻¹) · z`. Part of the printed `(R_1(X), R_1(Y))`-bimodule structure
of `Sum_2(C)`, induced by the `ΩX × ΩY` action.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def sumTwoRight (c : C(C, X × Y)) :
    GroupoidAlgebra K Y →ₐ[K] (Module.End K (SumTwoAssembly K c))ᵐᵒᵖ where
  toFun b := MulOpposite.op (DFinsupp.mapRange.linearMap fun q =>
    (hofibFinsuppRight K c (basepoint q.1, basepoint q.2) (b q.2)).unop)
  map_one' := by
    refine MulOpposite.unop_injective (LinearMap.ext fun v => DFinsupp.ext fun q => ?_)
    simp
  map_mul' a b := by
    refine MulOpposite.unop_injective (LinearMap.ext fun v => DFinsupp.ext fun q => ?_)
    simp
  map_zero' := by
    refine MulOpposite.unop_injective (LinearMap.ext fun v => DFinsupp.ext fun q => ?_)
    simp
  map_add' a b := by
    refine MulOpposite.unop_injective (LinearMap.ext fun v => DFinsupp.ext fun q => ?_)
    simp
  commutes' r := by
    refine MulOpposite.unop_injective (LinearMap.ext fun v => DFinsupp.ext fun q => ?_)
    simp [Algebra.algebraMap_eq_smul_one]

/-- On the summand of `q`, `sumTwoLeft` is the connected left action `hofibFinsuppLeft` of the
factor of `q.1`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumTwoLeft_apply (c : C(C, X × Y)) (a : GroupoidAlgebra K X) (v : SumTwoAssembly K c)
    (q : ZerothHomotopy X × ZerothHomotopy Y) :
    sumTwoLeft K c a v q = hofibFinsuppLeft K c (basepoint q.1, basepoint q.2) (a q.1) (v q) :=
  rfl

/-- On the summand of `q`, `sumTwoRight` is the connected right action `hofibFinsuppRight` of the
factor of `q.2`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumTwoRight_apply (c : C(C, X × Y)) (b : GroupoidAlgebra K Y) (v : SumTwoAssembly K c)
    (q : ZerothHomotopy X × ZerothHomotopy Y) :
    (sumTwoRight K c b).unop v q =
      (hofibFinsuppRight K c (basepoint q.1, basepoint q.2) (b q.2)).unop (v q) := by
  simp only [sumTwoRight, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    MulOpposite.unop_op, DFinsupp.mapRange.linearMap_apply, DFinsupp.mapRange_apply]

/-- The left action of `R_1(X)` and the right action of `R_1(Y)` on `Sum_2(C)` commute:
`Sum_2(C)` is an `(R_1(X), R_1(Y))`-bimodule, as printed.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumTwoLeft_commute (c : C(C, X × Y)) (a : GroupoidAlgebra K X)
    (b : GroupoidAlgebra K Y) :
    Commute (sumTwoLeft K c a) (sumTwoRight K c b).unop := by
  show sumTwoLeft K c a * (sumTwoRight K c b).unop = (sumTwoRight K c b).unop * sumTwoLeft K c a
  refine LinearMap.ext fun v => DFinsupp.ext fun q => ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, sumTwoLeft_apply, sumTwoRight_apply,
    sumTwoRight_apply, sumTwoLeft_apply]
  have h := LinearMap.congr_fun (hofibFinsuppLeft_commute K c _ (a q.1) (b q.2)).eq (v q)
  rw [Module.End.mul_apply, Module.End.mul_apply] at h
  exact h

/-- The decomposition of `Sum_2(C)` into summands, on both sides: the summand of each pair
`q = (c_X, c_Y)` of `Sum_2(C)` is the direct sum over the path components `i` of the apex of the
free modules `K[π₀ F_{q,i}]`, `F_{q,i}` the fibre of `c` restricted to `i` (`hofibFinsuppSigma`
on every summand).

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def sumTwoSigmaEquiv (c : C(C, X × Y)) :
    SumTwoAssembly K c ≃ₗ[K] Π₀ q : ZerothHomotopy X × ZerothHomotopy Y,
      ((Σ i : ZerothHomotopy C,
        ZerothHomotopy (hofib (c.comp (apexIncl i)) (basepoint q.1, basepoint q.2))) →₀ K) :=
  DFinsupp.mapRange.linearEquiv fun q => hofibFinsuppSigma K c (basepoint q.1, basepoint q.2)

/-- The piece of a path component `i` of the apex, read at a point `F` of its fibre over `p`: the
balanced product `R_1(X) ⊗_{R_1(C_i)} R_1(Y)` is `K[π₀ F_i]` (the printed
`Sum_2(C_i) := R_1(X) ⊗_{R_1(C_i)} R_1(Y) = R_0(F_i)`, on the path-connected apex `C_i`).

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def sumTwoPieceEquiv (c : C(C, X × Y)) (p : X × Y) (i : ZerothHomotopy C)
    (F : hofib (c.comp (apexIncl i)) p) :
    BalancedTensor K (c.comp (apexIncl i)) p F.1.2.1 (hofibPath _ p F) ≃ₗ[K]
      MonoidAlgebra K (ZerothHomotopy (hofib (c.comp (apexIncl i)) p)) :=
  haveI := apexComponent_pathConnected i
  balancedComponentsEquiv K (c.comp (apexIncl i)) p F.1.2.1 (hofibPath _ p F)

/-- `sumTwoPieceEquiv` on the class of `a ⊗ b` (loop classes): the basis element of the component
`(a, b⁻¹) · F` of the fibre over the apex component `i`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumTwoPieceEquiv_mk (c : C(C, X × Y)) (p : X × Y) (i : ZerothHomotopy C)
    (F : hofib (c.comp (apexIncl i)) p) (a : FundamentalGroup X p.1) (b : FundamentalGroup Y p.2) :
    sumTwoPieceEquiv K c p i F
        (balancedMk K _ p _ _ (MonoidAlgebra.single a 1) (MonoidAlgebra.single b 1)) =
      MonoidAlgebra.single ((hofibComponentAction (c.comp (apexIncl i)) p).smul
        ((fundamentalGroupProdEquiv p).symm (a, b⁻¹)) ⟦F⟧) 1 :=
  haveI := apexComponent_pathConnected i
  balancedComponentsEquiv_mk K (c.comp (apexIncl i)) p F.1.2.1 (hofibPath _ p F) a b

end Bimodule

section Apex

/-- The pair of path components of `X` and `Y` into which `c` maps the path component `i` of the
apex: the components of the two coordinates of `c` at the base point of `i`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
abbrev apexPair (c : C(C, X × Y)) (i : ZerothHomotopy C) : ZerothHomotopy X × ZerothHomotopy Y :=
  (⟦(c (basepoint i)).1⟧, ⟦(c (basepoint i)).2⟧)

/-- A point of the fibre of `c` restricted to the path component `i` of the apex, over the base
points of `apexPair c i`: the base point of `i`, with a path (chosen by `Joined.somePath`, in each
coordinate) from its image to the base points. The presentations below are read at this point;
another choice gives an isomorphic presentation (not proved here).

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def apexFibrePoint (c : C(C, X × Y)) (i : ZerothHomotopy C) :
    hofib (c.comp (apexIncl i)) (basepoint (apexPair c i).1, basepoint (apexPair c i).2) :=
  hofibMk (c.comp (apexIncl i)) _ ⟨basepoint i, mem_pathComponent_self _⟩
    ((Quotient.mk_out (s := pathSetoid X) (c (basepoint i)).1).symm.somePath.prod
      (Quotient.mk_out (s := pathSetoid Y) (c (basepoint i)).2).symm.somePath)

/-- The fibre of `c` restricted to the path component `i` of the apex, over the base points of a
pair `q = (c_X, c_Y)` of path components, is non-empty exactly when `c` maps `i` into `q`. So each
path component of the apex contributes to one summand of `Sum_2(C)` alone.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem nonempty_hofib_apexIncl_iff (c : C(C, X × Y)) (q : ZerothHomotopy X × ZerothHomotopy Y)
    (i : ZerothHomotopy C) :
    Nonempty (hofib (c.comp (apexIncl i)) (basepoint q.1, basepoint q.2)) ↔ q = apexPair c i := by
  constructor
  · rintro ⟨F⟩
    have hx : Joined (basepoint i) F.1.2.1.1 := F.1.2.1.2
    have hc : Joined (c (basepoint i)) (c F.1.2.1.1) := hx.map c.continuous
    have hγ : Joined (c F.1.2.1.1) (basepoint q.1, basepoint q.2) := ⟨hofibPath _ _ F⟩
    have h := hc.trans hγ
    refine Prod.ext ?_ ?_
    · exact ((Quotient.out_eq q.1).symm.trans
        (Quotient.sound (h.map continuous_fst).symm))
    · exact ((Quotient.out_eq q.2).symm.trans
        (Quotient.sound (h.map continuous_snd).symm))
  · rintro rfl
    exact ⟨apexFibrePoint c i⟩

/-- The path components of all the fibres `F_{q,i}` (over pairs `q` of components of `X`, `Y` and
components `i` of the apex) are those of the fibres `F_{apexPair c i, i}` alone: a component `z`
of the fibre over `i` at its own pair goes to `(apexPair c i, i, z)`, and every other fibre is
empty (`nonempty_hofib_apexIncl_iff`).

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def hofibPairsSigma (c : C(C, X × Y)) :
    (Σ i : ZerothHomotopy C, ZerothHomotopy
      (hofib (c.comp (apexIncl i)) (basepoint (apexPair c i).1, basepoint (apexPair c i).2))) ≃
    (Σ q : ZerothHomotopy X × ZerothHomotopy Y, Σ i : ZerothHomotopy C,
      ZerothHomotopy (hofib (c.comp (apexIncl i)) (basepoint q.1, basepoint q.2))) :=
  Equiv.ofBijective (fun z => ⟨apexPair c z.1, z.1, z.2⟩) (by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, z⟩ ⟨j, z'⟩ h
      obtain rfl : i = j := congrArg (fun s => s.2.1) h
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and] at h
      rw [h]
    · rintro ⟨q, i, z⟩
      obtain rfl := (nonempty_hofib_apexIncl_iff c q i).mp ⟨z.out⟩
      exact ⟨⟨i, z⟩, rfl⟩)

variable (K : Type*) [CommRing K]

/-- This file takes the direct sum over components, a convention (footnote 21, pdf p. 32), on the apex: `Sum_2(C)` is the direct sum, over the
path components `i` of the apex, of `K[π₀ F_i]`, `F_i` the fibre of `c` restricted to `i` over the
base points of the pair `apexPair c i` into which `c` maps `i`. The basis element of a component
`(i, z)` of the fibre goes to the basis element of `z` in the summand of `i`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33, with footnote 21, pdf p. 32.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def sumTwoApexEquiv (c : C(C, X × Y)) :
    SumTwoAssembly K c ≃ₗ[K] Π₀ i : ZerothHomotopy C, MonoidAlgebra K (ZerothHomotopy
      (hofib (c.comp (apexIncl i)) (basepoint (apexPair c i).1, basepoint (apexPair c i).2))) :=
  (sumTwoSigmaEquiv K c).trans <| (sigmaFinsuppLequivDFinsupp K).symm.trans <|
    (Finsupp.domLCongr (hofibPairsSigma c).symm).trans <| (sigmaFinsuppLequivDFinsupp K).trans <|
      DFinsupp.mapRange.linearEquiv fun _ => (MonoidAlgebra.coeffLinearEquiv K).symm

/-- `sumTwoApexEquiv` on a basis element: the component of the fibre over the pair `apexPair c i`
that comes from the component `z` of the fibre over the apex component `i` goes to the basis
element of `z` in the summand of `i`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumTwoApexEquiv_single [DecidableEq (ZerothHomotopy X × ZerothHomotopy Y)]
    [DecidableEq (ZerothHomotopy C)] (c : C(C, X × Y)) (i : ZerothHomotopy C)
    (z : ZerothHomotopy
      (hofib (c.comp (apexIncl i)) (basepoint (apexPair c i).1, basepoint (apexPair c i).2)))
    (r : K) :
    sumTwoApexEquiv K c (DFinsupp.single (apexPair c i)
        (MonoidAlgebra.single (hofibComponentsSigma c _ ⟨i, z⟩) r)) =
      DFinsupp.single i (MonoidAlgebra.single z r) := by
  have h1 : sumTwoSigmaEquiv K c (DFinsupp.single (apexPair c i)
      (MonoidAlgebra.single (hofibComponentsSigma c _ ⟨i, z⟩) r)) =
      DFinsupp.single (apexPair c i) (Finsupp.single ⟨i, z⟩ r) := by
    rw [sumTwoSigmaEquiv, DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_single,
      hofibFinsuppSigma_single]
  have h2 : (sigmaFinsuppLequivDFinsupp K).symm
      (DFinsupp.single (apexPair c i) (Finsupp.single ⟨i, z⟩ r) :
        Π₀ q : ZerothHomotopy X × ZerothHomotopy Y, ((Σ i : ZerothHomotopy C, ZerothHomotopy
          (hofib (c.comp (apexIncl i)) (basepoint q.1, basepoint q.2))) →₀ K)) =
      Finsupp.single ⟨apexPair c i, i, z⟩ r := by
    rw [LinearEquiv.symm_apply_eq, sigmaFinsuppLequivDFinsupp_apply]
    exact (sigmaFinsuppEquivDFinsupp_single (N := K)
      (η := fun q : ZerothHomotopy X × ZerothHomotopy Y => Σ j : ZerothHomotopy C,
        ZerothHomotopy (hofib (c.comp (apexIncl j)) (basepoint q.1, basepoint q.2)))
      ⟨apexPair c i, i, z⟩ r).symm
  have h3 : (hofibPairsSigma c).symm ⟨apexPair c i, i, z⟩ = ⟨i, z⟩ :=
    (hofibPairsSigma c).symm_apply_apply ⟨i, z⟩
  change (DFinsupp.mapRange.linearEquiv fun _ => (MonoidAlgebra.coeffLinearEquiv K).symm)
      (sigmaFinsuppLequivDFinsupp K (Finsupp.domLCongr (hofibPairsSigma c).symm
        ((sigmaFinsuppLequivDFinsupp K).symm (sumTwoSigmaEquiv K c _)))) = _
  rw [h1, h2, Finsupp.domLCongr_single, h3, sigmaFinsuppLequivDFinsupp_apply]
  have h4 : sigmaFinsuppAddEquivDFinsupp.toFun
      (Finsupp.single (⟨i, z⟩ : Σ j : ZerothHomotopy C, ZerothHomotopy
        (hofib (c.comp (apexIncl j)) (basepoint (apexPair c j).1, basepoint (apexPair c j).2)))
        r) = DFinsupp.single i (Finsupp.single z r) :=
    sigmaFinsuppEquivDFinsupp_single _ _
  rw [h4, DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_single]
  rfl

/-- The splitting of `π₀ F` over the path components of the apex respects the loop action: the
component `g · z` of the fibre over `i` goes to `g · z` in the fibre of `c`, for `g` in
`π₁(X × Y, p)`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem hofibComponentsSigma_smul (c : C(C, X × Y)) (p : X × Y) (i : ZerothHomotopy C)
    (g : FundamentalGroup (X × Y) p) (z : ZerothHomotopy (hofib (c.comp (apexIncl i)) p)) :
    hofibComponentsSigma c p ⟨i, (hofibComponentAction (c.comp (apexIncl i)) p).smul g z⟩ =
      (hofibComponentAction c p).smul g (hofibComponentsSigma c p ⟨i, z⟩) := by
  induction z using Quotient.inductionOn with | h F => ?_
  obtain ⟨ℓ, hℓ⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
  have hg : g = FundamentalGroup.fromPath ⟦ℓ⟧ := by rw [hℓ]
  subst hg
  rfl

/-- On the summand of `q`, `sumTwoLeft` acts on an element of that summand by the connected
left action of the factor of `q.1`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumTwoLeft_single [DecidableEq (ZerothHomotopy X × ZerothHomotopy Y)]
    (c : C(C, X × Y)) (a : GroupoidAlgebra K X) (q : ZerothHomotopy X × ZerothHomotopy Y)
    (m : MonoidAlgebra K (ZerothHomotopy (hofib c (basepoint q.1, basepoint q.2)))) :
    sumTwoLeft K c a (DFinsupp.single q m) =
      DFinsupp.single q (hofibFinsuppLeft K c _ (a q.1) m) := by
  refine DFinsupp.ext fun q' => ?_
  rw [sumTwoLeft_apply]
  by_cases h : q' = q
  · subst h
    rw [DFinsupp.single_eq_same, DFinsupp.single_eq_same]
  · rw [DFinsupp.single_eq_of_ne h, DFinsupp.single_eq_of_ne h, map_zero]

/-- On the summand of `q`, `sumTwoRight` acts on an element of that summand by the connected
right action of the factor of `q.2`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumTwoRight_single [DecidableEq (ZerothHomotopy X × ZerothHomotopy Y)]
    (c : C(C, X × Y)) (b : GroupoidAlgebra K Y) (q : ZerothHomotopy X × ZerothHomotopy Y)
    (m : MonoidAlgebra K (ZerothHomotopy (hofib c (basepoint q.1, basepoint q.2)))) :
    (sumTwoRight K c b).unop (DFinsupp.single q m) =
      DFinsupp.single q ((hofibFinsuppRight K c _ (b q.2)).unop m) := by
  refine DFinsupp.ext fun q' => ?_
  rw [sumTwoRight_apply]
  by_cases h : q' = q
  · subst h
    rw [DFinsupp.single_eq_same, DFinsupp.single_eq_same]
  · rw [DFinsupp.single_eq_of_ne h, DFinsupp.single_eq_of_ne h, map_zero]

/-- `sumTwoApexEquiv` carries the left action of `R_1(X)` on `Sum_2(C)` to the connected left
action on the summand of each apex component `i` (that of the factor of the component of `X`
into which `c` maps `i`): shown on the basis vectors of the summand of `apexPair c i`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumTwoApexEquiv_left [DecidableEq (ZerothHomotopy X × ZerothHomotopy Y)]
    [DecidableEq (ZerothHomotopy C)] (c : C(C, X × Y)) (i : ZerothHomotopy C)
    (z : ZerothHomotopy
      (hofib (c.comp (apexIncl i)) (basepoint (apexPair c i).1, basepoint (apexPair c i).2)))
    (a : GroupoidAlgebra K X) :
    sumTwoApexEquiv K c (sumTwoLeft K c a (DFinsupp.single (apexPair c i)
        (MonoidAlgebra.single (hofibComponentsSigma c _ ⟨i, z⟩) 1))) =
      DFinsupp.single i (hofibFinsuppLeft K (c.comp (apexIncl i)) _ (a (apexPair c i).1)
        (MonoidAlgebra.single z 1)) := by
  rw [sumTwoLeft_single]
  induction a (apexPair c i).1 using MonoidAlgebra.induction_on with
  | of g =>
    rw [hofibFinsuppLeft_of_single, hofibFinsuppLeft_of_single]
    exact (congrArg (fun w => sumTwoApexEquiv K c (DFinsupp.single (apexPair c i)
      (MonoidAlgebra.single w (1 : K)))) (hofibComponentsSigma_smul c _ i _ z).symm).trans
      (sumTwoApexEquiv_single K c i _ 1)
  | add x y hx hy =>
    rw [map_add, LinearMap.add_apply, DFinsupp.single_add, map_add, hx, hy, map_add,
      LinearMap.add_apply, DFinsupp.single_add]
  | smul r x hx =>
    rw [map_smul, LinearMap.smul_apply, DFinsupp.single_smul, map_smul, hx, map_smul,
      LinearMap.smul_apply, DFinsupp.single_smul]

/-- `sumTwoApexEquiv` carries the right action of `R_1(Y)` on `Sum_2(C)` to the connected right
action on the summand of each apex component `i`: shown on the basis vectors of the summand of
`apexPair c i`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumTwoApexEquiv_right [DecidableEq (ZerothHomotopy X × ZerothHomotopy Y)]
    [DecidableEq (ZerothHomotopy C)] (c : C(C, X × Y)) (i : ZerothHomotopy C)
    (z : ZerothHomotopy
      (hofib (c.comp (apexIncl i)) (basepoint (apexPair c i).1, basepoint (apexPair c i).2)))
    (b : GroupoidAlgebra K Y) :
    sumTwoApexEquiv K c ((sumTwoRight K c b).unop (DFinsupp.single (apexPair c i)
        (MonoidAlgebra.single (hofibComponentsSigma c _ ⟨i, z⟩) 1))) =
      DFinsupp.single i ((hofibFinsuppRight K (c.comp (apexIncl i)) _ (b (apexPair c i).2)).unop
        (MonoidAlgebra.single z 1)) := by
  rw [sumTwoRight_single]
  induction b (apexPair c i).2 using MonoidAlgebra.induction_on with
  | of m =>
    rw [hofibFinsuppRight_of_single, hofibFinsuppRight_of_single]
    exact (congrArg (fun w => sumTwoApexEquiv K c (DFinsupp.single (apexPair c i)
      (MonoidAlgebra.single w (1 : K)))) (hofibComponentsSigma_smul c _ i _ z).symm).trans
      (sumTwoApexEquiv_single K c i _ 1)
  | add x y hx hy =>
    rw [map_add, MulOpposite.unop_add, LinearMap.add_apply, DFinsupp.single_add, map_add, hx, hy,
      map_add, MulOpposite.unop_add, LinearMap.add_apply, DFinsupp.single_add]
  | smul r x hx =>
    rw [map_smul, MulOpposite.unop_smul, LinearMap.smul_apply, DFinsupp.single_smul, map_smul, hx,
      map_smul, MulOpposite.unop_smul, LinearMap.smul_apply, DFinsupp.single_smul]

/-- The printed presentation at `n = 2`, over spaces with any number of path components:
`Sum_2(C)` is the direct sum, over the path components `C_i` of the apex, of the balanced
products `R_1(X) ⊗_{R_1(C_i)} R_1(Y)` (read at the point `apexFibrePoint c i`), each being
`R_0(F_i)` (`sumTwoPieceEquiv`). The equivalence composes `sumTwoApexEquiv` with these piece
equivalences on each summand; this file takes the direct sum over components, a convention
(footnote 21, pdf p. 32).
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33, with footnote 21, pdf p. 32.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
def sumTwoBalancedEquiv (c : C(C, X × Y)) :
    SumTwoAssembly K c ≃ₗ[K] DirectSum (ZerothHomotopy C) fun i =>
      BalancedTensor K (c.comp (apexIncl i))
        (basepoint (apexPair c i).1, basepoint (apexPair c i).2)
        (apexFibrePoint c i).1.2.1 (hofibPath _ _ (apexFibrePoint c i)) :=
  (sumTwoApexEquiv K c).trans
    (DFinsupp.mapRange.linearEquiv fun i => (sumTwoPieceEquiv K c _ i (apexFibrePoint c i)).symm)

/-- `sumTwoApexEquiv` is a map of left `R_1(X)`-modules: on the summand of each apex component `i`
it carries the left action of `R_1(X)` on `Sum_2(C)` to the connected left action of the factor
of the component of `X` into which `c` maps `i`, on all elements.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumTwoApexEquiv_left_apply [DecidableEq (ZerothHomotopy X × ZerothHomotopy Y)]
    [DecidableEq (ZerothHomotopy C)] (c : C(C, X × Y)) (a : GroupoidAlgebra K X)
    (v : SumTwoAssembly K c) (i : ZerothHomotopy C) :
    sumTwoApexEquiv K c (sumTwoLeft K c a v) i =
      hofibFinsuppLeft K (c.comp (apexIncl i)) _ (a (apexPair c i).1)
        (sumTwoApexEquiv K c v i) := by
  have key : DFinsupp.lapply i ∘ₗ (sumTwoApexEquiv K c).toLinearMap ∘ₗ sumTwoLeft K c a =
      hofibFinsuppLeft K (c.comp (apexIncl i)) _ (a (apexPair c i).1) ∘ₗ DFinsupp.lapply i ∘ₗ
        (sumTwoApexEquiv K c).toLinearMap := by
    refine DFinsupp.lhom_ext' fun q => MonoidAlgebra.lhom_ext' fun w => LinearMap.ext_ring ?_
    obtain ⟨⟨i', z⟩, rfl⟩ := (hofibComponentsSigma c (basepoint q.1, basepoint q.2)).surjective w
    obtain rfl := (nonempty_hofib_apexIncl_iff c q i').mp ⟨z.out⟩
    change sumTwoApexEquiv K c (sumTwoLeft K c a (DFinsupp.single (apexPair c i')
        (MonoidAlgebra.single (hofibComponentsSigma c _ ⟨i', z⟩) 1))) i =
      hofibFinsuppLeft K (c.comp (apexIncl i)) _ (a (apexPair c i).1)
        (sumTwoApexEquiv K c (DFinsupp.single (apexPair c i')
          (MonoidAlgebra.single (hofibComponentsSigma c _ ⟨i', z⟩) 1)) i)
    rw [sumTwoApexEquiv_left, sumTwoApexEquiv_single]
    by_cases h : i' = i
    · subst h
      rw [DFinsupp.single_eq_same, DFinsupp.single_eq_same]
    · rw [DFinsupp.single_eq_of_ne (Ne.symm h), DFinsupp.single_eq_of_ne (Ne.symm h), map_zero]
  exact LinearMap.congr_fun key v

/-- `sumTwoApexEquiv` is a map of right `R_1(Y)`-modules: on the summand of each apex component
`i` it carries the right action of `R_1(Y)` on `Sum_2(C)` to the connected right action of the
factor of the component of `Y` into which `c` maps `i`, on all elements.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumTwoApexEquiv_right_apply [DecidableEq (ZerothHomotopy X × ZerothHomotopy Y)]
    [DecidableEq (ZerothHomotopy C)] (c : C(C, X × Y)) (b : GroupoidAlgebra K Y)
    (v : SumTwoAssembly K c) (i : ZerothHomotopy C) :
    sumTwoApexEquiv K c ((sumTwoRight K c b).unop v) i =
      (hofibFinsuppRight K (c.comp (apexIncl i)) _ (b (apexPair c i).2)).unop
        (sumTwoApexEquiv K c v i) := by
  have key : DFinsupp.lapply i ∘ₗ (sumTwoApexEquiv K c).toLinearMap ∘ₗ (sumTwoRight K c b).unop =
      (hofibFinsuppRight K (c.comp (apexIncl i)) _ (b (apexPair c i).2)).unop ∘ₗ
        DFinsupp.lapply i ∘ₗ (sumTwoApexEquiv K c).toLinearMap := by
    refine DFinsupp.lhom_ext' fun q => MonoidAlgebra.lhom_ext' fun w => LinearMap.ext_ring ?_
    obtain ⟨⟨i', z⟩, rfl⟩ := (hofibComponentsSigma c (basepoint q.1, basepoint q.2)).surjective w
    obtain rfl := (nonempty_hofib_apexIncl_iff c q i').mp ⟨z.out⟩
    change sumTwoApexEquiv K c ((sumTwoRight K c b).unop (DFinsupp.single (apexPair c i')
        (MonoidAlgebra.single (hofibComponentsSigma c _ ⟨i', z⟩) 1))) i =
      (hofibFinsuppRight K (c.comp (apexIncl i)) _ (b (apexPair c i).2)).unop
        (sumTwoApexEquiv K c (DFinsupp.single (apexPair c i')
          (MonoidAlgebra.single (hofibComponentsSigma c _ ⟨i', z⟩) 1)) i)
    rw [sumTwoApexEquiv_right, sumTwoApexEquiv_single]
    by_cases h : i' = i
    · subst h
      rw [DFinsupp.single_eq_same, DFinsupp.single_eq_same]
    · rw [DFinsupp.single_eq_of_ne (Ne.symm h), DFinsupp.single_eq_of_ne (Ne.symm h), map_zero]
  exact LinearMap.congr_fun key v

end Apex

section BalancedActions

variable (K : Type*) [CommRing K]

/-- `balancedComponentsEquiv` carries the left action of every element of `K[π₁ X]` (not only of
loop classes) on the balanced product to the left action on `K[π₀ F]`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedComponentsEquiv_left_all [PathConnectedSpace C] (c : C(C, X × Y)) (p : X × Y)
    (x : C) (γ : Path (c x) p) (a₁ : MonoidAlgebra K (FundamentalGroup X p.1))
    (v : BalancedTensor K c p x γ) :
    balancedComponentsEquiv K c p x γ (balancedLeft K c p x γ a₁ v) =
      hofibFinsuppLeft K c p a₁ (balancedComponentsEquiv K c p x γ v) := by
  induction a₁ using MonoidAlgebra.induction_on with
  | of g => exact balancedComponentsEquiv_left K c p x γ g v
  | add y z hy hz =>
    rw [balancedLeft_add, LinearMap.add_apply, map_add, hy, hz, map_add, LinearMap.add_apply]
  | smul r y hy =>
    rw [balancedLeft_smul, LinearMap.smul_apply, map_smul, hy, map_smul, LinearMap.smul_apply]

/-- `balancedComponentsEquiv` carries the right action of every element of `K[π₁ Y]` (not only of
loop classes) on the balanced product to the right action on `K[π₀ F]`.

See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem balancedComponentsEquiv_right_all [PathConnectedSpace C] (c : C(C, X × Y)) (p : X × Y)
    (x : C) (γ : Path (c x) p) (b₁ : MonoidAlgebra K (FundamentalGroup Y p.2))
    (v : BalancedTensor K c p x γ) :
    balancedComponentsEquiv K c p x γ (balancedRight K c p x γ b₁ v) =
      (hofibFinsuppRight K c p b₁).unop (balancedComponentsEquiv K c p x γ v) := by
  induction b₁ using MonoidAlgebra.induction_on with
  | of m => exact balancedComponentsEquiv_right K c p x γ m v
  | add y z hy hz =>
    rw [balancedRight_add, LinearMap.add_apply, map_add, hy, hz, map_add, MulOpposite.unop_add,
      LinearMap.add_apply]
  | smul r y hy =>
    rw [balancedRight_smul, LinearMap.smul_apply, map_smul, hy, map_smul, MulOpposite.unop_smul,
      LinearMap.smul_apply]

/-- The printed presentation carries the bimodule structure on the left: under
`sumTwoBalancedEquiv`, an element `a` of `R_1(X)` acts on the part of the apex component `i` by
left multiplication by its factor at the component of `X` into which `c` maps `i`,
`a · (a' ⊗ b) = a_{c_X} a' ⊗ b`, in `R_1(X) ⊗_{R_1(C_i)} R_1(Y)`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumTwoBalancedEquiv_left [DecidableEq (ZerothHomotopy X × ZerothHomotopy Y)]
    [DecidableEq (ZerothHomotopy C)] (c : C(C, X × Y)) (a : GroupoidAlgebra K X)
    (v : SumTwoAssembly K c) (i : ZerothHomotopy C) :
    sumTwoBalancedEquiv K c (sumTwoLeft K c a v) i =
      balancedLeft K (c.comp (apexIncl i)) _ _ (hofibPath _ _ (apexFibrePoint c i))
        (a (apexPair c i).1) (sumTwoBalancedEquiv K c v i) := by
  haveI := apexComponent_pathConnected i
  apply (sumTwoPieceEquiv K c _ i (apexFibrePoint c i)).injective
  change sumTwoPieceEquiv K c _ i (apexFibrePoint c i)
      ((sumTwoPieceEquiv K c _ i (apexFibrePoint c i)).symm
        (sumTwoApexEquiv K c (sumTwoLeft K c a v) i)) =
    balancedComponentsEquiv K (c.comp (apexIncl i)) _ _ (hofibPath _ _ (apexFibrePoint c i))
      (balancedLeft K (c.comp (apexIncl i)) _ _ (hofibPath _ _ (apexFibrePoint c i))
        (a (apexPair c i).1) ((sumTwoPieceEquiv K c _ i (apexFibrePoint c i)).symm
          (sumTwoApexEquiv K c v i)))
  rw [LinearEquiv.apply_symm_apply, sumTwoApexEquiv_left_apply, balancedComponentsEquiv_left_all]
  exact congrArg _ (LinearEquiv.apply_symm_apply
    (sumTwoPieceEquiv K c _ i (apexFibrePoint c i)) _).symm

/-- The printed presentation carries the bimodule structure on the right: under
`sumTwoBalancedEquiv`, an element `b` of `R_1(Y)` acts on the part of the apex component `i` by
right multiplication by its factor at the component of `Y` into which `c` maps `i`,
`(a ⊗ b') · b = a ⊗ b' b_{c_Y}`, in `R_1(X) ⊗_{R_1(C_i)} R_1(Y)`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered
(1-morphisms), pdf p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
theorem sumTwoBalancedEquiv_right [DecidableEq (ZerothHomotopy X × ZerothHomotopy Y)]
    [DecidableEq (ZerothHomotopy C)] (c : C(C, X × Y)) (b : GroupoidAlgebra K Y)
    (v : SumTwoAssembly K c) (i : ZerothHomotopy C) :
    sumTwoBalancedEquiv K c ((sumTwoRight K c b).unop v) i =
      balancedRight K (c.comp (apexIncl i)) _ _ (hofibPath _ _ (apexFibrePoint c i))
        (b (apexPair c i).2) (sumTwoBalancedEquiv K c v i) := by
  haveI := apexComponent_pathConnected i
  apply (sumTwoPieceEquiv K c _ i (apexFibrePoint c i)).injective
  change sumTwoPieceEquiv K c _ i (apexFibrePoint c i)
      ((sumTwoPieceEquiv K c _ i (apexFibrePoint c i)).symm
        (sumTwoApexEquiv K c ((sumTwoRight K c b).unop v) i)) =
    balancedComponentsEquiv K (c.comp (apexIncl i)) _ _ (hofibPath _ _ (apexFibrePoint c i))
      (balancedRight K (c.comp (apexIncl i)) _ _ (hofibPath _ _ (apexFibrePoint c i))
        (b (apexPair c i).2) ((sumTwoPieceEquiv K c _ i (apexFibrePoint c i)).symm
          (sumTwoApexEquiv K c v i)))
  rw [LinearEquiv.apply_symm_apply, sumTwoApexEquiv_right_apply,
    balancedComponentsEquiv_right_all]
  exact congrArg _ (LinearEquiv.apply_symm_apply
    (sumTwoPieceEquiv K c _ i (apexFibrePoint c i)) _).symm

end BalancedActions

end HomotopyGaugeTheory
