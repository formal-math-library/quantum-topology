import Canon.Lemmas.AlgebraicTopology.RelativeCup
import Canon.Lemmas.CobordismProgram.Realization.UnitEquivalence
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.StableMappingClass.GroupCompletion.WeakEquivalence

/-!
# Cohomology classes of a realisation and simplicial cocycles

The classes modulo 2 of the geometric realisation of a simplicial set `K` are the classes of the
cocycles of `K`, since the unit from `K` to the singular simplices of its realisation is a weak
equivalence.  The classes of a space embed into those of the realisation of its singular simplices.

## Main definitions and results

* `AlgebraicTopology.RestrictsTo x c`: the class `x` of the realisation restricts to the class of
  the cocycle `c`.
* `AlgebraicTopology.exists_restrictsTo`, `AlgebraicTopology.RestrictsTo.eq_iff`: every cocycle is
  the restriction of one class.
* `AlgebraicTopology.RestrictsTo.map`, `AlgebraicTopology.RestrictsTo.cup`: restriction is natural
  and multiplicative.
* `AlgebraicTopology.map_realizationMap_injective`: the realisation of the singular simplices.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory StableMappingClass

namespace AlgebraicTopology

/-- The integers modulo 2, in any universe. -/
abbrev TwoElements : Type u := ULift.{u} (ZMod 2)

/-- A cochain modulo 2, in any universe. -/
def upCochain {K : SSet.{u}} {n : ℕ} (φ : K _⦋n⦌ → ZMod 2) : K _⦋n⦌ → TwoElements.{u} :=
  fun σ => ULift.up (φ σ)

section Space

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- The coboundary of a cochain of a space modulo 2, in any universe. -/
theorem coboundary_upCochain (φ : singularCochain X (ZMod 2) n) :
    SSet.coboundary (upCochain φ) = upCochain (singularCoboundary (ZMod 2) X (ZMod 2) n φ) := by
  funext σ
  refine Eq.trans ?_ (map_sum (AddEquiv.ulift.{0, u} (α := ZMod 2)).symm (fun j : Fin (n + 2) =>
    (-1 : ℤ) ^ (j : ℕ) • φ ((TopCat.toSSet.obj (TopCat.of X)).δ j σ)) Finset.univ).symm
  exact Finset.sum_congr rfl fun j _ =>
    (map_zsmul (AddEquiv.ulift.{0, u} (α := ZMod 2)).symm _ _).symm

/-- A cochain is relative to the empty set. -/
theorem mem_relativeCochains_of_empty (φ : singularCochain X (ZMod 2) n) :
    φ ∈ relativeCochains (ZMod 2) X (ZMod 2) ∅ n :=
  mem_relativeCochains_iff_forall.2 fun _ hσ => (hσ (Classical.arbitrary _)).elim

/-- A cochain modulo 2 is a coboundary in the sense of simplicial sets exactly if it is one of the
space. -/
theorem isCoboundary_upCochain_iff {φ : singularCochain X (ZMod 2) n} :
    IsCoboundary (upCochain φ) ↔ φ ∈ relativeCoboundaries (ZMod 2) X (ZMod 2) ∅ n := by
  have hup {k : ℕ} {a b : singularCochain X (ZMod 2) k} (h : upCochain a = upCochain b) : a = b :=
    funext fun σ => congrArg ULift.down (congrFun h σ)
  cases n with
  | zero => exact ⟨fun h => hup h, fun h => congrArg upCochain h⟩
  | succ n =>
    refine ⟨fun ⟨a, ha⟩ => ⟨fun σ => (a σ).down, mem_relativeCochains_of_empty _, hup ?_⟩,
      fun ⟨a, _, ha⟩ => ⟨upCochain a, ?_⟩⟩
    · rw [← coboundary_upCochain]
      exact ha
    · rw [coboundary_upCochain, ha]

end Space

section Realization

open CobordismProgram.Realization

variable {K L : SSet.{u}} {n : ℕ}

/-- The pullback of a coboundary is a coboundary. -/
theorem isCoboundary_pullCochain (g : K ⟶ L) {c : L _⦋n⦌ → TwoElements.{u}} (hc : IsCoboundary c) :
    IsCoboundary (SSet.pullCochain g c) := by
  cases n with
  | zero => exact congrArg (SSet.pullCochain g) hc
  | succ n =>
    obtain ⟨a, rfl⟩ := hc
    exact ⟨SSet.pullCochain g a, SSet.coboundary_pullCochain g a⟩

/-- The difference of coboundaries is a coboundary. -/
theorem isCoboundary_sub {c d : K _⦋n⦌ → TwoElements.{u}} (hc : IsCoboundary c)
    (hd : IsCoboundary d) : IsCoboundary (c - d) := by
  rw [sub_eq_add_neg]
  exact hc.add hd.neg

/-- The difference of a cochain with itself is a coboundary. -/
theorem isCoboundary_sub_self (c : K _⦋n⦌ → TwoElements.{u}) : IsCoboundary (c - c) := by
  rw [sub_self]
  exact isCoboundary_zero

/-- The restriction to `K` of a cochain of its realisation. -/
noncomputable def restrictCochain (φ : singularCochain (SSet.toTop.obj K) (ZMod 2) n) :
    K _⦋n⦌ → TwoElements.{u} :=
  SSet.pullCochain (sSetTopAdj.unit.app K) (upCochain φ)

/-- The class `x` of the realisation of `K` restricts to the class of the cocycle `c` of `K`. -/
def RestrictsTo (x : relativeCohomology (ZMod 2) (SSet.toTop.obj K) (ZMod 2) ∅ n)
    (c : K _⦋n⦌ → TwoElements.{u}) : Prop :=
  ∃ φ : relativeCocycles (ZMod 2) (SSet.toTop.obj K) (ZMod 2) ∅ n, Submodule.Quotient.mk φ = x ∧
    IsCoboundary (restrictCochain φ.1 - c)

/-- The restriction of a cocycle is a cocycle. -/
theorem coboundary_restrictCochain (φ : relativeCocycles (ZMod 2) (SSet.toTop.obj K) (ZMod 2) ∅ n) :
    SSet.coboundary (restrictCochain φ.1) = 0 :=
  (SSet.coboundary_pullCochain _ _).trans (congrArg (SSet.pullCochain (sSetTopAdj.unit.app K))
    ((coboundary_upCochain φ.1).trans (congrArg upCochain φ.2.2)))

/-- Every class of the realisation restricts to a cocycle. -/
theorem exists_cocycle_restrictsTo
    (x : relativeCohomology (ZMod 2) (SSet.toTop.obj K) (ZMod 2) ∅ n) :
    ∃ c, SSet.coboundary c = 0 ∧ RestrictsTo x c := by
  obtain ⟨φ, rfl⟩ := relativeCohomology.exists_mk_eq x
  exact ⟨_, coboundary_restrictCochain φ, φ, rfl, isCoboundary_sub_self _⟩

/-- Every cocycle of `K` is the restriction of a class of the realisation. -/
theorem exists_restrictsTo {c : K _⦋n⦌ → TwoElements.{u}} (hc : SSet.coboundary c = 0) :
    ∃ x, RestrictsTo x c := by
  obtain ⟨φ, hφ, h⟩ := exists_pull_sub_isCoboundary (isWeakEquivalence_sSetTopAdj_unit K) hc
  refine ⟨Submodule.Quotient.mk ⟨fun σ => (φ σ).down, mem_relativeCochains_of_empty _, ?_⟩, _, rfl,
    h⟩
  have e := (coboundary_upCochain (X := SSet.toTop.obj K) fun σ => (φ σ).down).symm.trans hφ
  exact funext fun σ => congrArg ULift.down (congrFun e σ)

/-- A class of the realisation is determined by its restriction. -/
theorem RestrictsTo.eq_iff {x y : relativeCohomology (ZMod 2) (SSet.toTop.obj K) (ZMod 2) ∅ n}
    {c d : K _⦋n⦌ → TwoElements.{u}} (hx : RestrictsTo x c) (hy : RestrictsTo y d) :
    x = y ↔ IsCoboundary (c - d) := by
  obtain ⟨φ, rfl, h⟩ := hx
  obtain ⟨ψ, rfl, h'⟩ := hy
  have e : (Submodule.Quotient.mk φ : relativeCohomology (ZMod 2) (SSet.toTop.obj K) (ZMod 2) ∅ n) =
      Submodule.Quotient.mk ψ ↔ IsCoboundary (restrictCochain φ.1 - restrictCochain ψ.1) := by
    rw [Submodule.Quotient.eq]
    refine (isCoboundary_upCochain_iff (φ := φ.1 - ψ.1)).symm.trans
      ⟨isCoboundary_pullCochain (sSetTopAdj.unit.app K), isCoboundary_of_pull
        (isWeakEquivalence_sSetTopAdj_unit K) (c := upCochain (φ.1 - ψ.1)) ?_⟩
    refine (coboundary_upCochain (φ.1 - ψ.1)).trans (congrArg upCochain ?_)
    rw [map_sub, (φ.2.2 : _ = _), (ψ.2.2 : _ = _), sub_zero]
    rfl
  rw [e]
  constructor
  · intro hd
    have := isCoboundary_sub (hd.add h') h
    rwa [show restrictCochain φ.1 - restrictCochain ψ.1 + (restrictCochain ψ.1 - d) -
      (restrictCochain φ.1 - c) = c - d by abel] at this
  · intro hd
    have := isCoboundary_sub (h.add hd) h'
    rwa [show restrictCochain φ.1 - c + (c - d) - (restrictCochain ψ.1 - d) =
      restrictCochain φ.1 - restrictCochain ψ.1 by abel] at this

/-- Restriction is natural. -/
theorem RestrictsTo.map {x : relativeCohomology (ZMod 2) (SSet.toTop.obj L) (ZMod 2) ∅ n}
    {c : L _⦋n⦌ → TwoElements.{u}} (hx : RestrictsTo x c) (g : K ⟶ L) :
    RestrictsTo (relativeCohomology.map (ZMod 2) (ZMod 2) n (SSet.toTop.map g).hom
      (Set.mapsTo_empty _ ∅) x) (SSet.pullCochain g c) := by
  obtain ⟨φ, rfl, h⟩ := hx
  refine ⟨_, rfl, ?_⟩
  have e : restrictCochain (singularCochainMap (ZMod 2) (ZMod 2) n (SSet.toTop.map g).hom φ.1) =
      SSet.pullCochain g (restrictCochain φ.1) := funext fun σ =>
    congr(upCochain φ.1 ($((sSetTopAdj.unit.naturality g).symm).app (op ⦋n⦌) σ))
  exact (congrArg (fun a => IsCoboundary (a - SSet.pullCochain g c)) e).mpr
    (isCoboundary_pullCochain g h)

/-! ### Cup products -/

variable {p q N : ℕ}

/-- The simplicialCup product of cochains of `K` modulo 2. -/
def simplicialCup (p q N : ℕ) (c : K _⦋p⦌ → TwoElements.{u}) (d : K _⦋q⦌ → TwoElements.{u}) :
    K _⦋N⦌ → TwoElements.{u} :=
  cochainCupAux (LinearMap.mul TwoElements.{u} TwoElements.{u}) p q N c d

/-- The product of a coboundary and a cocycle is a coboundary. -/
theorem isCoboundary_cup_left (h : p + q = N) {c : K _⦋p⦌ → TwoElements.{u}}
    {d : K _⦋q⦌ → TwoElements.{u}} (hc : IsCoboundary c) (hd : SSet.coboundary d = 0) :
    IsCoboundary (simplicialCup p q N c d) := by
  cases p with
  | zero =>
    rw [simplicialCup, show c = 0 from hc, map_zero]
    exact isCoboundary_zero
  | succ p =>
    obtain ⟨a, rfl⟩ := hc
    obtain rfl : N = p + q + 1 := by omega
    refine ⟨simplicialCup p q (p + q) a d, funext fun s =>
      (cochainCupAux_leibniz _ p q a d s).trans ?_⟩
    change _ + (-1 : ℤ) ^ p • cochainCupAux _ p (q + 1) (p + q + 1) a (SSet.coboundary d) s = _
    rw [hd, map_zero, Pi.zero_apply, smul_zero, add_zero]
    rfl

/-- The product of a cocycle and a coboundary is a coboundary. -/
theorem isCoboundary_cup_right (h : p + q = N) {c : K _⦋p⦌ → TwoElements.{u}}
    {d : K _⦋q⦌ → TwoElements.{u}} (hc : SSet.coboundary c = 0) (hd : IsCoboundary d) :
    IsCoboundary (simplicialCup p q N c d) := by
  cases q with
  | zero =>
    rw [simplicialCup, show d = 0 from hd, map_zero]
    exact isCoboundary_zero
  | succ q =>
    obtain ⟨b, rfl⟩ := hd
    obtain rfl : N = p + q + 1 := by omega
    refine ⟨(-1 : ℤ) ^ p • simplicialCup p q (p + q) c b, (map_zsmul
      (SSet.coboundaryHom (A := TwoElements.{u}) K (p + q)) _ _).trans ?_⟩
    have e : SSet.coboundary (simplicialCup p q (p + q) c b) =
        (-1 : ℤ) ^ p • simplicialCup p (q + 1) (p + q + 1) c (SSet.coboundary b) := by
      refine funext fun s => (cochainCupAux_leibniz _ p q c b s).trans ?_
      change cochainCupAux _ (p + 1) q (p + q + 1) (SSet.coboundary c) b s + _ = _
      rw [hc, map_zero, LinearMap.zero_apply, Pi.zero_apply, zero_add]
      rfl
    rw [SSet.coboundaryHom_apply, e, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
      one_smul]

/-- Restriction is multiplicative. -/
theorem RestrictsTo.cup {x : relativeCohomology (ZMod 2) (SSet.toTop.obj K) (ZMod 2) ∅ p}
    {y : relativeCohomology (ZMod 2) (SSet.toTop.obj K) (ZMod 2) ∅ q} {c : K _⦋p⦌ → TwoElements.{u}}
    {d : K _⦋q⦌ → TwoElements.{u}} (hx : RestrictsTo x c) (hy : RestrictsTo y d)
    (hc : SSet.coboundary c = 0) :
    RestrictsTo (relativeCupProduct (LinearMap.mul (ZMod 2) (ZMod 2)) x y)
      (simplicialCup p q (p + q) c d) := by
  obtain ⟨φ, rfl, h⟩ := hx
  obtain ⟨ψ, rfl, h'⟩ := hy
  have e : restrictCochain (cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) p q φ.1 ψ.1) =
      simplicialCup p q (p + q) (restrictCochain φ.1) (restrictCochain ψ.1) := by
    have hη {k m : ℕ} (f : ⦋k⦌ ⟶ ⦋m⦌) (σ : K _⦋m⦌) :=
      NatTrans.naturality_apply (sSetTopAdj.unit.app K) f.op σ
    exact funext fun σ => (congrArg₂ (fun a b => ULift.up (φ.1 a * ψ.1 b)) (hη _ σ) (hη _ σ)).symm
  refine ⟨_, rfl, (congrArg (fun a => IsCoboundary (a - _)) e).mpr ?_⟩
  have e1 := (isCoboundary_cup_left rfl h (coboundary_restrictCochain ψ)).add
    (isCoboundary_cup_right rfl hc h')
  simp only [simplicialCup, map_sub, LinearMap.sub_apply] at e1 ⊢
  rwa [sub_add_sub_cancel] at e1

section Counit

variable {X : Type u} [TopologicalSpace X]

variable (X) in
/-- The realisation of the singular simplices maps to the space. -/
noncomputable def realizationMap : C(SSet.toTop.obj (TopCat.toSSet.obj (TopCat.of X)), X) :=
  (sSetTopAdj.counit.app (TopCat.of X)).hom

/-- A class of a space restricts to its cocycles on the realisation of the singular simplices. -/
theorem restrictsTo_map_realizationMap (φ : relativeCocycles (ZMod 2) X (ZMod 2) ∅ n) :
    RestrictsTo (relativeCohomology.map (ZMod 2) (ZMod 2) n (realizationMap X)
      (Set.mapsTo_empty _ ∅) (Submodule.Quotient.mk φ)) (upCochain φ.1) := by
  have e : restrictCochain (singularCochainMap (ZMod 2) (ZMod 2) n (realizationMap X) φ.1) =
      upCochain φ.1 := funext fun σ =>
    congr(upCochain φ.1 ($(sSetTopAdj.right_triangle_components (TopCat.of X)).app (op ⦋n⦌) σ))
  exact ⟨_, rfl, (congrArg (fun a => IsCoboundary (a - upCochain φ.1)) e).mpr
    (isCoboundary_sub_self _)⟩

/-- A class of a space is determined by its pullback to the realisation of the singular
simplices. -/
theorem map_realizationMap_injective : Function.Injective
    (relativeCohomology.map (ZMod 2) (ZMod 2) n (realizationMap X) (Set.mapsTo_empty _ ∅) :
      relativeCohomology (ZMod 2) X (ZMod 2) ∅ n → _) := by
  intro a b h
  obtain ⟨φ, rfl⟩ := relativeCohomology.exists_mk_eq a
  obtain ⟨ψ, rfl⟩ := relativeCohomology.exists_mk_eq b
  have e := ((restrictsTo_map_realizationMap φ).eq_iff (restrictsTo_map_realizationMap ψ)).1 h
  exact (Submodule.Quotient.eq _).2 (isCoboundary_upCochain_iff.1 e)

end Counit

end Realization

end AlgebraicTopology
