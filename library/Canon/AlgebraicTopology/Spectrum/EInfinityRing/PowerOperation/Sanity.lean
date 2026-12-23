import Canon.AlgebraicTopology.Spectrum.EInfinityRing.PowerOperation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

universe u

open CategoryTheory Limits Simplicial Opposite EInfinityRingSpace

noncomputable section

namespace EInfinityPowerOperationSanity

section Helpers

variable (P : Operad.EInfinityPair.{0})

/-- The carrier of a discrete ring as an `E∞` ring space is discrete. -/
instance discreteTopology (R : Type) [CommRing R] : DiscreteTopology (ofCommRing P R).carrier :=
  ⟨rfl⟩

/-- A discrete space has only constant paths. -/
theorem eq_of_joined_discrete {X : Type} [TopologicalSpace X] [DiscreteTopology X] {a b : X}
    (h : Joined a b) : a = b := by
  obtain ⟨γ⟩ := h
  simpa using PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)

/-- `π₀` of a discrete ring `R`, regarded as an `E∞` ring space, is `R`. -/
def discretePi0Equiv (R : Type) [CommRing R] : ZerothHomotopy (ofCommRing P R).carrier ≃ R where
  toFun := ZerothHomotopy.lift (fun x => (show R from x)) fun _ _ h =>
    eq_of_joined_discrete (X := (ofCommRing P R).carrier) ⟨h⟩
  invFun x := ZerothHomotopy.mk (show (ofCommRing P R).carrier from x)
  left_inv x := by induction x; rfl
  right_inv _ := rfl

/-- The commutative ring `π₀R = R` of a discrete ring `R`. -/
def discretePi0 (R : Type) [CommRing R] : (ofCommRing P R).Pi0Ring where
  ring := CommRingCat.of R
  equiv := (discretePi0Equiv P R).symm
  map_add x y := congrArg (ZerothHomotopy.mk (X := (ofCommRing P R).carrier))
    (by simp [Fin.sum_univ_two] : (x + y : R) = ∑ i, ![x, y] i)
  map_mul x y := congrArg (ZerothHomotopy.mk (X := (ofCommRing P R).carrier))
    (by simp [Fin.prod_univ_two] : (x * y : R) = ∏ i, ![x, y] i)

end Helpers

section PowerOperation

variable {X : Type u} [TopologicalSpace X]

/-- `θ(g; x₀, x₀) = x₀` for every `g ∈ C(2)`, `x₀ = θ₀(∗)` the basepoint of an `E∞` space. -/
theorem act_basepoint_pair (E : EInfinitySpace X) (g : E.op.ops 2) :
    E.alg.act g ![E.alg.act default Fin.elim0, E.alg.act default Fin.elim0] =
      E.alg.act default Fin.elim0 := by
  set x₀ := E.alg.act default Fin.elim0
  have h0 : ∀ n : ℕ, n = 0 → ∀ (e : E.op.ops n) (y : Fin n → X), E.alg.act e y = x₀ := by
    rintro n rfl e y
    rw [Subsingleton.elim e default, Subsingleton.elim y Fin.elim0]
  have key := E.alg.act_comp (fun _ : Fin 2 => 0) g (fun _ => default) (fun _ => x₀)
  have hv : (![x₀, x₀] : Fin 2 → X) = fun _ => E.alg.act default fun _ : Fin 0 => x₀ :=
    funext fun i => by
      fin_cases i <;> exact congrArg (E.alg.act default) (Subsingleton.elim _ _)
  rw [hv, ← key]
  exact h0 _ (by simp) _ _

/-- At the basepoint `x₀ = θ₀(∗)` of an `E∞` space the power operation is trivial:
`µ(x₀) = 1 ∈ π₁(X, x₂)` (the map `BΣ₂ → X` is constant). -/
theorem powerOperation_basepoint (E : EInfinitySpace X) :
    E.powerOperation (E.alg.act default Fin.elim0) = 1 := by
  have hl : E.powerLoop (E.alg.act default Fin.elim0) = Path.refl _ :=
    DFunLike.ext _ _ fun t =>
      (act_basepoint_pair E (E.swapPath t)).trans (act_basepoint_pair E E.binaryOp).symm
  rw [EInfinitySpace.powerOperation, hl]
  rfl

/-- The lift to `C(2)` of the generating loop of `BΣ₂` is not closed: its endpoints `c` and `c·τ`
differ, since `Σ₂` acts freely on `C(2)` (it represents the nontrivial element of
`π₁(C(2)/Σ₂)`). -/
theorem swapPath_source_ne_target (E : EInfinitySpace X) : E.swapPath 0 ≠ E.swapPath 1 := by
  rw [Path.source, Path.target]
  intro h
  have h1 := E.isEInfinity.1 2 _ _ h.symm
  have h2 := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h1
  simp only [Equiv.swap_apply_left, Equiv.Perm.coe_one, id_eq] at h2
  exact absurd h2 (by decide)

/-- A square of paths whose left side is constant and whose top and bottom agree has a
null-homotopic right side. -/
theorem homotopic_refl_of_square {a a' b b' : X} (A : Path a a') (B : Path a' b') (C : Path a b)
    (D : Path b b') (h : (A.trans B).Homotopic (C.trans D)) (hA : ∀ t, A t = a)
    (hBC : ∀ t, B t = C t) (hb : b = b') : (D.cast rfl hb).Homotopic (Path.refl b) := by
  have ha : a = a' := (hA 1).symm.trans A.target
  subst ha hb
  rw [show A = Path.refl a from Path.ext (funext hA), show B = C from Path.ext (funext hBC)] at h
  rw [Path.cast_rfl_rfl]
  have e1 : D.Homotopic ((Path.refl b).trans D) := ⟨(Path.Homotopy.reflTrans D).symm⟩
  have e2 : ((Path.refl b).trans D).Homotopic ((C.symm.trans C).trans D) :=
    Path.Homotopic.hcomp ⟨Path.Homotopy.reflSymmTrans C⟩ (Path.Homotopic.refl D)
  have e3 : ((C.symm.trans C).trans D).Homotopic (C.symm.trans (C.trans D)) :=
    ⟨Path.Homotopy.transAssoc _ _ _⟩
  have e4 : (C.symm.trans (C.trans D)).Homotopic (C.symm.trans ((Path.refl a).trans C)) :=
    Path.Homotopic.hcomp (Path.Homotopic.refl _) h.symm
  have e5 : (C.symm.trans ((Path.refl a).trans C)).Homotopic (C.symm.trans C) :=
    Path.Homotopic.hcomp (Path.Homotopic.refl _) ⟨Path.Homotopy.reflTrans C⟩
  have e6 : (C.symm.trans C).Homotopic (Path.refl b) := ⟨(Path.Homotopy.reflSymmTrans C).symm⟩
  exact e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6))))

/-- `µ(x) = 1` for every `x` in the path component of the basepoint `x₀ = θ₀(∗)`
(the free homotopy `θ(γ(t); q(s), q(s))` along a path `q : x₀ ⇝ x`). -/
theorem powerOperation_eq_one_of_joined (E : EInfinitySpace X) {x : X}
    (hx : Joined (E.alg.act default Fin.elim0) x) : E.powerOperation x = 1 := by
  obtain ⟨q⟩ := hx
  set x₀ := E.alg.act default Fin.elim0
  have hc : ∀ (c : E.op.ops 2) (y : X),
      E.alg.act (E.op.relabel (Equiv.swap 0 1) c) ![y, y] = E.alg.act c ![y, y] :=
    fun c y => by
      rw [E.alg.act_relabel]
      exact congrArg (E.alg.act c) (funext fun i => by fin_cases i <;> rfl)
  let f : C(E.op.ops 2, X) := ⟨fun c => E.alg.act c ![x₀, x₀],
    (E.alg.continuous_act 2).comp (continuous_id.prodMk continuous_const)⟩
  let g : C(E.op.ops 2, X) := ⟨fun c => E.alg.act c ![x, x],
    (E.alg.continuous_act 2).comp (continuous_id.prodMk continuous_const)⟩
  let F : f.Homotopy g :=
    { toFun := fun p => E.alg.act p.2 ![q p.1, q p.1]
      continuous_toFun := (E.alg.continuous_act 2).comp (continuous_snd.prodMk
        ((q.continuous.comp continuous_fst).matrixVecCons
          ((q.continuous.comp continuous_fst).matrixVecCons continuous_const)))
      map_zero_left := fun c => by simp only [Path.source]; rfl
      map_one_left := fun c => by simp only [Path.target]; rfl }
  have hL := homotopic_refl_of_square (E.swapPath.map f.continuous) (F.evalAt _)
    (F.evalAt E.binaryOp) (E.swapPath.map g.continuous)
    (Path.Homotopic.map_trans_evalAt F E.swapPath)
    (fun t => (act_basepoint_pair E _).trans (act_basepoint_pair E _).symm)
    (fun t => hc E.binaryOp (q t)) (hc E.binaryOp x).symm
  have hl : E.powerLoop x = (E.swapPath.map g.continuous).cast rfl (hc E.binaryOp x).symm :=
    Path.ext rfl
  rw [EInfinitySpace.powerOperation, hl]
  exact congrArg FundamentalGroup.fromPath (Quotient.sound hL)

/-- `θ(c; y, x₀)` lies in the path component of `y`, for `c ∈ C(2)` and `x₀ = θ₀(∗)`. -/
theorem joined_act_basepoint_right (E : EInfinitySpace X) (c : E.op.ops 2) (y : X) :
    Joined (E.alg.act c ![y, E.alg.act default Fin.elim0]) y := by
  have hjoin : ∀ n (e : E.op.ops n), n = 1 → Joined (E.alg.act e fun _ => y) y := by
    rintro n e rfl
    obtain ⟨γ, ⟨H⟩, -⟩ := E.isEInfinity.2 1
    have hp : Joined e E.op.one := (Joined.symm ⟨H.evalAt e⟩).trans ⟨H.evalAt E.op.one⟩
    have h1 : E.alg.act E.op.one (fun _ : Fin 1 => y) = y := E.alg.act_one _
    exact (hp.map (f := fun c : E.op.ops 1 => E.alg.act c fun _ => y)
      ((E.alg.continuous_act 1).comp (continuous_id.prodMk continuous_const))).trans
      ((congrArg (Joined · y) h1).mpr (Joined.refl y))
  let js : Fin 2 → ℕ := ![1, 0]
  let d : ∀ i, E.op.ops (js i) :=
    Fin.cons (α := fun i => E.op.ops (js i)) E.op.one
      (Fin.cons (α := fun i => E.op.ops (js i.succ)) (default : E.op.ops 0) finZeroElim)
  have key := E.alg.act_comp js c d fun _ => y
  have hv : (![y, E.alg.act default Fin.elim0] : Fin 2 → X) =
      fun i => E.alg.act (d i) fun _ => y := funext fun i => by
    fin_cases i
    · exact show y = E.alg.act E.op.one fun _ => y from (E.alg.act_one fun _ => y).symm
    · exact show E.alg.act default Fin.elim0 = E.alg.act (default : E.op.ops 0) fun _ => y from
        congrArg (E.alg.act default) (Subsingleton.elim _ _)
  rw [hv, ← key]
  exact hjoin _ _ (by simp [js])

/-- For the additive `E∞` structure of the discrete ring `ℤ`, the point `x₂` of `x = 3` is
`3 + 3 = 6`. -/
theorem square_additive_int (P : Operad.EInfinityPair.{0}) :
    (⟨P.add, P.isEInfinity_add, (ofCommRing P ℤ).addAct⟩ :
      EInfinitySpace (ofCommRing P ℤ).carrier).square (show (ofCommRing P ℤ).carrier from (3 : ℤ)) =
      show (ofCommRing P ℤ).carrier from (6 : ℤ) := by
  show ∑ i : Fin 2, ![(3 : ℤ), 3] i = 6
  norm_num [Fin.sum_univ_two]

end PowerOperation

section Multiplicative

/-- For the discrete ring `ℤ`, the multiplicative `E∞` structure gives `x₂ = 3 · 3 = 9` at
`x = 3` (the additive one would give `6`). -/
theorem mulEInfinitySpace_square_int (P : Operad.EInfinityPair.{0}) :
    (ofCommRing P ℤ).mulEInfinitySpace.square (show (ofCommRing P ℤ).carrier from (3 : ℤ)) =
      show (ofCommRing P ℤ).carrier from (9 : ℤ) := by
  show ∏ i : Fin 2, ![(3 : ℤ), 3] i = 9
  norm_num [Fin.prod_univ_two]

/-- `η_m(1) = 0`, pointwise: the multiplicative power operation at the unit `1 = ξ₀(∗)`
of any `E∞` ring is the trivial element of `π₁(A)`. -/
theorem mulPowerOperation_one {P : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace P)
    (R : A.Pi0Ring) : A.mulPowerOperation R A.one = 1 := by
  have h1 : A.mulEInfinitySpace.powerOperation A.one = 1 :=
    powerOperation_basepoint A.mulEInfinitySpace
  simp only [EInfinityRingSpace.mulPowerOperation, h1, map_one]

/-- The unit `1` of the ring `π₀A` is the class `[ξ₀(∗)]` of the multiplicative
basepoint. -/
theorem pi0Ring_equiv_one {P : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace P)
    (R : A.Pi0Ring) : R.equiv 1 = .mk A.one := by
  obtain ⟨y, hy⟩ := ZerothHomotopy.mk_surjective (R.equiv 1)
  have key := R.map_mul 1 (R.equiv.symm (.mk A.one))
  rw [one_mul, Equiv.apply_symm_apply, ← hy] at key
  rw [← hy, key]
  exact Quotient.sound (joined_act_basepoint_right A.mulEInfinitySpace _ y).symm

/-- `η_m(1) = 0` on the class `1 ∈ π₀A`: `etaMul R 1` is the trivial element of `π₁(A)`,
whichever representative of the component of `1` it evaluates at. -/
theorem etaMul_one {P : Operad.EInfinityPair.{u}} (A : EInfinityRingSpace P) (R : A.Pi0Ring) :
    A.etaMul R 1 = 1 := by
  have hx : ZerothHomotopy.mk (ZerothHomotopy.mk_surjective (R.equiv 1)).choose = .mk A.one :=
    (ZerothHomotopy.mk_surjective (R.equiv 1)).choose_spec.trans (pi0Ring_equiv_one A R)
  have h1 : A.mulEInfinitySpace.powerOperation
      (ZerothHomotopy.mk_surjective (R.equiv 1)).choose = 1 :=
    powerOperation_eq_one_of_joined A.mulEInfinitySpace (Quotient.exact hx.symm)
  simp only [EInfinityRingSpace.etaMul, EInfinityRingSpace.mulPowerOperation, h1, map_one]

end Multiplicative

section Rational

variable (P : Operad.EInfinityPair.{0})

/-- The discrete field `ℚ` is a rational `E∞` ring. -/
theorem isRational_rat : (ofCommRing P ℚ).IsRational :=
  ⟨discretePi0 P ℚ, fun n hn => show IsUnit (n : ℚ) from (Nat.cast_ne_zero.2 hn).isUnit⟩

/-- The zero ring is a rational `E∞` ring (`0` is a `ℚ`-vector space). -/
theorem isRational_punit : (ofCommRing P PUnit).IsRational :=
  ⟨discretePi0 P PUnit, fun _ _ => ⟨⟨1, 1, rfl, rfl⟩, rfl⟩⟩

/-- The discrete ring `ℤ` is not a rational `E∞` ring: `2` is not a unit of `π₀ = ℤ`, whatever
ring structure on `π₀` is chosen. -/
theorem not_isRational_int : ¬ (ofCommRing P ℤ).IsRational := by
  rintro ⟨R, hR⟩
  let e := discretePi0Equiv P ℤ
  let ψ : R.ring → ℤ := fun r => e (R.equiv r)
  have hadd : ∀ r s, ψ (r + s) = ψ r + ψ s := fun r s => by
    have h : ψ (r + s) = ∑ i, ![ψ r, ψ s] i := by
      show e (R.equiv (r + s)) = _
      rw [R.map_add, ← e.symm_apply_apply (R.equiv r), ← e.symm_apply_apply (R.equiv s)]
      rfl
    rw [h, Fin.sum_univ_two]; rfl
  have hmul : ∀ r s, ψ (r * s) = ψ r * ψ s := fun r s => by
    have h : ψ (r * s) = ∏ i, ![ψ r, ψ s] i := by
      show e (R.equiv (r * s)) = _
      rw [R.map_mul, ← e.symm_apply_apply (R.equiv r), ← e.symm_apply_apply (R.equiv s)]
      rfl
    rw [h, Fin.prod_univ_two]; rfl
  have hsurj : ∀ z : ℤ, ∃ r, ψ r = z := fun z =>
    ⟨R.equiv.symm (e.symm z), by simp only [ψ, Equiv.apply_symm_apply]⟩
  have hone : ψ 1 = 1 := by
    obtain ⟨r, hr⟩ := hsurj 1
    have := hmul 1 r
    rw [one_mul, hr, mul_one] at this
    exact this.symm
  obtain ⟨b, hb⟩ := (hR 2 two_ne_zero).exists_right_inv
  have h2 : ((2 : ℕ) : R.ring) = 1 + 1 := Nat.cast_two.trans one_add_one_eq_two.symm
  have := congrArg ψ hb
  rw [hmul, h2, hadd, hone] at this
  omega

end Rational

section Moduli

variable {C D : Type u} [Category.{u} C] [Category.{u} D]

/-- If some `E∞` ring `c` has underlying homotopy commutative ring isomorphic (not necessarily
equal) to `E`, the moduli space `M(E)` has a point. -/
theorem moduli_nonempty (G : C ⥤ D) (E : D) (c : C) (α : G.obj c ≅ E) :
    Nonempty ((SSet.moduliOfEInfinityStructures (nerveMap.{u, u} G) E) _⦋0⦌) := by
  let F := ObjectProperty.ι (fun f : Over E => IsIso f.hom) ⋙ Over.forget E
  let b : IsoOver E := ⟨Over.mk α.hom, inferInstanceAs (IsIso α.hom)⟩
  have w : SSet.yonedaEquiv.symm (nerveEquiv.symm c) ≫ nerveMap.{u, u} G =
      SSet.yonedaEquiv.symm (nerveEquiv.symm b) ≫ nerveMap.{u, u} F := by
    apply SSet.yonedaEquiv.injective
    exact ComposableArrows.ext₀ rfl
  exact ⟨SSet.yonedaEquiv (pullback.lift _ _ w)⟩

/-- If no `E∞` ring has underlying homotopy commutative ring isomorphic to `E`, the moduli space
`M(E)` is empty. -/
theorem moduli_isEmpty (G : C ⥤ D) (E : D) (h : ∀ c, IsEmpty (G.obj c ≅ E)) :
    IsEmpty ((SSet.moduliOfEInfinityStructures (nerveMap.{u, u} G) E) _⦋0⦌) := by
  refine ⟨fun v => ?_⟩
  let F := ObjectProperty.ι (fun f : Over E => IsIso f.hom) ⋙ Over.forget E
  have hv := ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := nerveMap.{u, u} G) (g := nerveMap.{u, u} F)) (op ⦋0⦌)) v
  set a := (pullback.fst (nerveMap.{u, u} G) (nerveMap.{u, u} F)).app (op ⦋0⦌) v
  set b := (pullback.snd (nerveMap.{u, u} G) (nerveMap.{u, u} F)).app (op ⦋0⦌) v
  have hobj : G.obj (nerveEquiv a) = (nerveEquiv b).obj.left := congrArg nerveEquiv hv
  have := (nerveEquiv b).property
  exact (h (nerveEquiv a)).false (eqToIso hobj ≪≫ asIso (nerveEquiv b).obj.hom)

/-- The edge `mkOfLe 0 1 = 𝟙` of `Δ¹` fixes every `1`-simplex of a nerve. -/
theorem nerve_map_mkOfLe (σ : (nerve C) _⦋1⦌) (i j : Fin 2) (hij : i ≤ j) (hi : i = 0)
    (hj : j = 1) : (nerve C).map (SimplexCategory.mkOfLe i j hij).op σ = σ := by
  subst hi hj
  have e : SimplexCategory.mkOfLe (n := 1) 0 1 hij = 𝟙 _ := by
    ext j; fin_cases j <;> rfl
  rw [e]
  exact Functor.map_id_apply (nerve C) (op ⦋1⦌) σ

/-- A morphism `h : c ⟶ c'` of `E∞` rings over `f` (`G h = f`) is a point of `M(f)`. -/
theorem moduliHom_nonempty (G : C ⥤ D) {c c' : C} (f : G.obj c ⟶ G.obj c') (h : c ⟶ c')
    (hf : G.map h = f) :
    Nonempty ((SSet.moduliOfEInfinityStructuresHom (nerveMap.{u, u} G) (X := nerve C)
      (nerveEquiv.symm c) (nerveEquiv.symm c') f).obj (op ⦋0⦌)) := by
  refine ⟨⟨ComposableArrows.mk₁ h, ⟨⟨ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ rfl⟩,
    fun i => ?_⟩⟩⟩
  fin_cases i
  subst hf
  exact (congrArg ((nerveMap G).app _)
    (nerve_map_mkOfLe (ComposableArrows.mk₁ h) _ _ _ rfl rfl)).trans (nerveMap_app_mk₁ G h)

/-- If `f` is not the image under `G` of any morphism of `E∞` rings, `M(f)` has no point (even
when `c` and `c'` have other morphisms between them). -/
theorem moduliHom_isEmpty (G : C ⥤ D) {c c' : C} (f : G.obj c ⟶ G.obj c')
    (h : ∀ {c₀ c₁ : C} (g : c₀ ⟶ c₁), ComposableArrows.mk₁ (G.map g) ≠ ComposableArrows.mk₁ f) :
    IsEmpty ((SSet.moduliOfEInfinityStructuresHom (nerveMap.{u, u} G) (X := nerve C)
      (nerveEquiv.symm c) (nerveEquiv.symm c') f).obj (op ⦋0⦌)) := by
  refine ⟨fun ⟨σ, hσ⟩ => ?_⟩
  obtain ⟨c₀, c₁, g, rfl⟩ := ComposableArrows.mk₁_surjective (σ : ComposableArrows C 1)
  exact h g ((nerveMap_app_mk₁ G g).symm.trans ((congrArg ((nerveMap G).app _)
    (nerve_map_mkOfLe (ComposableArrows.mk₁ g) _ _ _ rfl rfl)).symm.trans (hσ.2 0)))

end Moduli

end EInfinityPowerOperationSanity
