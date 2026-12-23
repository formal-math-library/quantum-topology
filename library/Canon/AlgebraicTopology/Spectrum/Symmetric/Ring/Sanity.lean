import Canon.AlgebraicTopology.Spectrum.Symmetric.Ring
import Canon.Lemmas.FoundationalLemmas.SymmetricRing.MonoidRing
import Canon.Lemmas.FoundationalLemmas.SymmetricRing.GradedMonoidRing
import Canon.Lemmas.FoundationalLemmas.SymmetricRing.Symmetry
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases

/-!
# Tests for bimorphisms and monoids for the smash product

The sphere spectrum is a commutative monoid under concatenation of coordinates, bimorphisms out of
a pair with the sphere are morphisms, bimorphisms have a symmetry, and monoids for the smash
product agree with symmetric ring spectra given by products and two unit maps.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.SymmetricSpectrum

/-- The unique non-base `k`-simplex of `S⁰`. -/
def openCubeZero (k : SimplexCategoryᵒᵖ) : OpenCube.{u} 0 k := ⟨Fin.elim0, fun i => i.elim0⟩

/-- In a smash monoid the unit `ι₁ : S¹ → R₁` is central:
`χ_{n,1} μ_{n,1}(x, ι t) = μ_{1,n}(ι t, x)` (the centrality axiom of the explicit definition,
Schwede Definition 1.3). -/
theorem SmashMonoid.unit_central (M : SmashMonoid.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : (M.X.X n).obj k) (v : OpenCube.{u} 1 k) :
    (M.X.act (n + 1) (Equiv.Perm.blockShuffle n 1)).hom.app k
        ((M.mul.b n 1 (n + 1) rfl).app k ⟨x, (M.one.app 1).app k (some v)⟩) =
      (M.mul.b 1 n (n + 1) (Nat.add_comm 1 n)).app k ⟨(M.one.app 1).app k (some v), x⟩ := by
  rw [M.mul_one, M.one_mul]

/-- In a smash monoid the unit `ι₀ ∈ R₀` is a two-sided unit:
`μ_{p,0}(x, ι₀) = x = μ_{0,p}(ι₀, x)`. -/
theorem SmashMonoid.unit_level_zero (M : SmashMonoid.{u}) (p : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : (M.X.X p).obj k) :
    (M.mul.b p 0 p rfl).app k ⟨x, (M.one.app 0).app k (some (openCubeZero k))⟩ = x ∧
      (M.mul.b 0 p p (Nat.zero_add p)).app k ⟨(M.one.app 0).app k (some (openCubeZero k)), x⟩ =
        x := by
  have hχ : Equiv.Perm.blockShuffle p 0 = 1 := Equiv.ext fun ⟨i, hi⟩ => Fin.ext (by
    simp [Equiv.Perm.blockShuffle, finAddFlip_apply_mk_left (show i < p from hi)])
  refine ⟨M.mul_one p 0 k x _, (M.one_mul p 0 k x _).trans ?_⟩
  rw [hχ, map_one]
  try rfl

/-- The left bilinearity law of a bimorphism at `q = 2` uses `1 × χ_{1,2}`, where
`χ_{1,2} = (1 2)(0 1)` moves the circle coordinate from the front of the last block to its end. -/
theorem Bimorphism.σ_left_two {X Y Z : SSet.SymmetricSpectrum.{u}} (b : Bimorphism X Y Z)
    (p : ℕ) :
    (b.b p 2 (p + 2) rfl ▷ Δ[1]) ≫ Z.σ (p + 2) =
      (α_ _ _ _).hom ≫ (X.X p ◁ lift (snd _ _) (fst _ _)) ≫ (α_ _ _ _).inv ≫ (X.σ p ▷ Y.X 2) ≫
        b.b (p + 1) 2 (p + 2 + 1) (Nat.add_right_comm p 1 2) ≫
          (Z.act (p + 2 + 1)
            (Equiv.Perm.blockSum p 3 (1, Equiv.swap 1 2 * Equiv.swap 0 1))).hom := by
  have h : Equiv.Perm.blockShuffleTo 1 2 3 (Nat.add_comm 1 2) = Equiv.swap 1 2 * Equiv.swap 0 1 :=
    Equiv.ext fun i => by fin_cases i <;> rfl
  rw [← h]
  exact b.σ_left p 2

/-- Commutativity with the shuffle twist makes the left unit law follow from the right one: data
with associativity, the right unit law and commutativity is a commutative smash monoid. -/
theorem CommSmashMonoid.exists_of_mul_one (X : SSet.SymmetricSpectrum.{u}) (mul : Bimorphism X X X)
    (one : Hom sphereSpectrum.{u} X)
    (assoc : ∀ p q r, (mul.b p q (p + q) rfl ▷ X.X r) ≫ mul.b (p + q) r (p + q + r) rfl =
      (α_ _ _ _).hom ≫ (X.X p ◁ mul.b q r (q + r) rfl) ≫
        mul.b p (q + r) (p + q + r) (Nat.add_assoc p q r).symm)
    (mul_one : ∀ p q k (x : (X.X p).obj k) (v : OpenCube.{u} q k),
      (mul.b p q (p + q) rfl).app k ⟨x, (one.app q).app k (some v)⟩ =
        iterStructureMap X.σ p k q x v.1)
    (comm : ∀ p q, lift (snd _ _) (fst _ _) ≫ mul.b q p (p + q) (Nat.add_comm q p) =
      mul.b p q (p + q) rfl ≫ (X.act (p + q) (Equiv.Perm.blockShuffle p q)).hom) :
    ∃ M : CommSmashMonoid.{u}, M.X = X :=
  ⟨{ X := X, mul := mul, one := one, mul_assoc := assoc, mul_one := mul_one, mul_comm := comm
     one_mul := fun p q k x v => (ConcreteCategory.congr_hom (NatTrans.congr_app (comm p q) k)
        ⟨x, (one.app q).app k (some v)⟩).trans
          (congrArg (fun z => (X.act (p + q) (Equiv.Perm.blockShuffle p q)).hom.app k z)
            (mul_one p q k x v)) }, rfl⟩

/-- In a commutative smash monoid the level-zero multiplication `R₀ ∧ R₀ → R₀` is commutative. -/
theorem CommSmashMonoid.mul_comm_level_zero (M : CommSmashMonoid.{u}) (k : SimplexCategoryᵒᵖ)
    (x y : (M.X.X 0).obj k) :
    (M.mul.b 0 0 0 rfl).app k ⟨x, y⟩ = (M.mul.b 0 0 0 rfl).app k ⟨y, x⟩ := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (M.mul_comm 0 0) k) ⟨y, x⟩
  have hχ : Equiv.Perm.blockShuffle 0 0 = 1 := Equiv.ext fun i => i.elim0
  rw [hχ, map_one] at h
  exact h

/-- Level `0` of `HA` is `A` in every simplicial degree: `a ↦ a · [S⁰ ∖ ∗]` is a bijection. -/
theorem eilenbergMacLane_level_zero (A : Type u) [AddCommGroup A] (k : SimplexCategoryᵒᵖ) :
    Function.Bijective (fun a : A => (ReducedLinearization.of A ((sphereLevel.{u} 0).obj k) none a
      (some (openCubeZero k)) : ((eilenbergMacLane A).X 0).obj k)) := by
  refine ⟨fun a b hab => ?_, fun y => ?_⟩
  · obtain ⟨c, hc⟩ := QuotientAddGroup.eq.1 hab
    have e1 : (Finsupp.single (none : (sphereLevel.{u} 0).obj k) c) (some (openCubeZero k)) = 0 :=
      Finsupp.single_eq_of_ne (Option.some_ne_none _)
    have e2 : (-Finsupp.single (some (openCubeZero k) : (sphereLevel.{u} 0).obj k) a +
        Finsupp.single (some (openCubeZero k)) b) (some (openCubeZero k)) = -a + b := by
      rw [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.single_eq_same, Finsupp.single_eq_same]
    exact neg_add_eq_zero.1 (e2.symm.trans ((DFunLike.congr_fun hc _).symm.trans e1))
  · obtain ⟨F, rfl⟩ := QuotientAddGroup.mk_surjective y
    induction F using Finsupp.induction_linear with
    | zero => exact ⟨0, congrArg QuotientAddGroup.mk (Finsupp.single_zero _)⟩
    | add F G hF hG =>
      obtain ⟨a, ha⟩ := hF
      obtain ⟨b, hb⟩ := hG
      exact ⟨a + b, (congrArg QuotientAddGroup.mk (Finsupp.single_add _ a b)).trans
        (congrArg₂ (fun p q : ((sphereLevel.{u} 0).obj k →₀ A) ⧸ (Finsupp.singleAddHom
          (none : (sphereLevel.{u} 0).obj k) : A →+ _).range => p + q) ha hb)⟩
    | single x a =>
      rcases x with _ | w
      · exact ⟨0, (congrArg QuotientAddGroup.mk (Finsupp.single_zero _)).trans
          ((QuotientAddGroup.eq_zero_iff (N := (Finsupp.singleAddHom
            (none : (sphereLevel.{u} 0).obj k) : A →+ _).range) (Finsupp.single none a)).2
              ⟨a, rfl⟩).symm⟩
      · obtain rfl : w = openCubeZero k := Subtype.ext (funext fun i => i.elim0)
        exact ⟨a, rfl⟩

/-- The structure map of `HA` is the linear extension of that of `S`:
`σ(a · x, t) = a · σ(x, t)`. -/
theorem eilenbergMacLane_σ_of (A : Type u) [AddCommGroup A] (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (a : A) (x : (sphereLevel.{u} n).obj k) (t : (Δ[1] : SSet.{u}).obj k) :
    ((eilenbergMacLane A).σ n).app k ⟨ReducedLinearization.of A _ none a x, t⟩ =
      ReducedLinearization.of A ((sphereLevel.{u} (n + 1)).obj k) none a
        ((sphereLevelσ n).app k ⟨x, t⟩) :=
  congrArg QuotientAddGroup.mk (Finsupp.mapDomain_single
    (f := fun y => (sphereLevelσ.{u} n).app k ⟨y, t⟩) (a := x) (b := a))

end SSet.SymmetricSpectrum

namespace PointedSSet

/-- `S⁰ = (S¹)^∧0` has exactly two vertices (it is not the one-point space). -/
theorem circleSmashPow_zero_card :
    Nat.card ((circleSmashPow.{0} 0).right.V.obj (op ⦋0⦌)) = 2 := by
  let e : SSet.OpenCube.{0} 0 (op ⦋0⦌) ≃ Unit :=
    ⟨fun _ => (), fun _ => ⟨Fin.elim0, fun i => i.elim0⟩,
      fun _ => Subtype.ext (funext fun i => i.elim0), fun _ => rfl⟩
  exact (Nat.card_congr (Equiv.optionCongr e)).trans (by simp)

/-- `S¹` is the simplicial circle `Δ[1]/∂Δ[1]`: one vertex, and a non-base `1`-simplex. -/
theorem circleSmashPow_one_simplices :
    Subsingleton ((circleSmashPow.{0} 1).right.V.obj (op ⦋0⦌)) ∧
      ∃ s t : (circleSmashPow.{0} 1).right.V.obj (op ⦋1⦌), s ≠ t := by
  have none_of : ∀ x : Option (SSet.OpenCube.{0} 1 (op ⦋0⦌)), x = none := by
    rintro (_ | ⟨v, h⟩)
    · rfl
    · exact (h 0 fun hs => by
        have := Fintype.card_le_of_surjective _ hs
        simp at this).elim
  exact ⟨⟨fun a b => (none_of a).trans (none_of b).symm⟩,
    some ⟨fun _ => SSet.stdSimplex.objMk (n := ⦋1⦌) (m := op ⦋1⦌) OrderHom.id,
      fun _ hb => hb fun j => ⟨j, rfl⟩⟩, none, Option.some_ne_none _⟩

open CategoryTheory.Limits in
/-- `S¹` with its (trivial) `Σ₁`-action is the simplicial circle `Δ[1]/∂Δ[1]`: the pointed
simplicial set `Δ[1]¹/∂` underlying `circleSmashPow 1` is isomorphic to the pushout
`PointedSSet.circle`, a non-base simplex `v` going to the image of the interior simplex `v₀` of
`Δ[1]`, the basepoint to the basepoint. -/
theorem circleSmashPow_one_iso_circle :
    Nonempty (PointedGSSet.toPointedSSet (G := Equiv.Perm (Fin 1))
      (PointedSSet.circleSmashPow.{0} 1) ≅ PointedSSet.circle.{0}) := by
  let i := (SSet.boundary.{0} 1).ι
  let c := toUnit (SSet.boundary.{0} 1 : SSet.{0})
  have hb : ∀ k (t : (Δ[1] : SSet.{0}).obj k), t ∈ (SSet.boundary.{0} 1).obj k →
      (pushout.inl i c).app k t = (pushout.inr i c).app k PUnit.unit := fun k t ht =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (pushout.condition (f := i) (g := c)) k)
      ⟨t, ht⟩
  let f : SSet.sphereLevel.{0} 1 ⟶ pushout i c :=
    { app k := TypeCat.ofHom fun x => x.elim ((pushout.inr i c).app k PUnit.unit)
        fun v => (pushout.inl i c).app k (v.1 0)
      naturality k k' θ := by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        cases x with
        | none =>
          exact (ConcreteCategory.congr_hom ((pushout.inr i c).naturality θ) PUnit.unit)
        | some v =>
          refine (?_ : _ = (pushout.inl i c).app k' ((Δ[1] : SSet.{0}).map θ (v.1 0))).trans
            (ConcreteCategory.congr_hom ((pushout.inl i c).naturality θ) (v.1 0))
          by_cases h : ∀ j, SSet.CubeInterior k' ((Δ[1] : SSet.{0}).map θ (v.1 j))
          · exact congrArg (fun y : Option (SSet.OpenCube.{0} 1 k') => y.elim
              ((pushout.inr i c).app k' PUnit.unit) fun w => (pushout.inl i c).app k' (w.1 0))
              (dif_pos h : SSet.OpenCube.normalize _ = some ⟨_, h⟩)
          · refine (congrArg (fun y : Option (SSet.OpenCube.{0} 1 k') => y.elim
              ((pushout.inr i c).app k' PUnit.unit) fun w => (pushout.inl i c).app k' (w.1 0))
              (dif_neg h : SSet.OpenCube.normalize _ = none)).trans (hb _ _ ?_).symm
            by_contra h'
            exact h fun j => by rwa [Subsingleton.elim j 0] }
  let g₀ : (Δ[1] : SSet.{0}) ⟶ SSet.sphereLevel.{0} 1 :=
    { app k := TypeCat.ofHom fun t => SSet.OpenCube.normalize fun _ => t
      naturality k k' θ := by
        refine ConcreteCategory.hom_ext _ _ fun t => ?_
        change SSet.OpenCube.normalize (fun _ : Fin 1 => (Δ[1] : SSet.{0}).map θ t) =
          SSet.OpenCube.lift (fun v j => (Δ[1] : SSet.{0}).map θ (v j))
            (SSet.OpenCube.normalize fun _ : Fin 1 => t)
        by_cases h : SSet.CubeInterior k t
        · rw [show SSet.OpenCube.normalize (fun _ : Fin 1 => t) = some ⟨_, fun _ => h⟩ from
            dif_pos _]
          rfl
        · rw [show SSet.OpenCube.normalize (fun _ : Fin 1 => t) = none from
            dif_neg fun h' => h (h' 0)]
          exact dif_neg fun h' => h fun ht => h' 0 ((SSet.boundary.{0} 1).map θ ht) }
  have hg : i ≫ g₀ = c ≫ SSet.SymmetricSpectrum.sphereSpectrum.{0}.base 1 :=
    NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun t => dif_neg fun h => h 0 t.2)
  let g : pushout i c ⟶ SSet.sphereLevel.{0} 1 :=
    pushout.desc g₀ (SSet.SymmetricSpectrum.sphereSpectrum.{0}.base 1) hg
  refine ⟨Under.isoMk ⟨f, g, ?_, ?_⟩ ?_⟩
  · refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
    cases x with
    | none =>
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (pushout.inr_desc g₀ _ hg) k)
        PUnit.unit
    | some v =>
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pushout.inl_desc g₀ _ hg) k)
        (v.1 0)).trans ((dif_pos fun _ => v.2 0 : SSet.OpenCube.normalize _ = some _).trans ?_)
      exact congrArg some (Subtype.ext (funext fun j => by rw [Subsingleton.elim j 0]))
  · refine pushout.hom_ext ?_ ?_
    · refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun t => ?_)
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app (pushout.inl_desc_assoc
        (f := i) (g := c) g₀ _ hg f) k) t
      refine e.trans ?_
      by_cases h : SSet.CubeInterior k t
      · exact congrArg (fun y : Option (SSet.OpenCube.{0} 1 k) => y.elim
          ((pushout.inr i c).app k PUnit.unit) fun w => (pushout.inl i c).app k (w.1 0))
          (dif_pos fun _ => h : SSet.OpenCube.normalize (fun _ => t) = some _)
      · exact (congrArg (fun y : Option (SSet.OpenCube.{0} 1 k) => y.elim
          ((pushout.inr i c).app k PUnit.unit) fun w => (pushout.inl i c).app k (w.1 0))
          (dif_neg fun h' => h (h' 0) : SSet.OpenCube.normalize (fun _ => t) = none)).trans
            (hb k t (not_not.1 h)).symm
    · refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app (pushout.inr_desc_assoc
        (f := i) (g := c) g₀ _ hg f) k) x
      exact e
  · refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_)
    rfl

/-- `γ ∈ Σₚ` acts on a non-base simplex of `Sᵖ` by `(t₁, …, tₚ) ↦ (t_{γ⁻¹(1)}, …, t_{γ⁻¹(p)})`. -/
theorem circleSmashPow_ρ_some (p : ℕ) (γ : Equiv.Perm (Fin p)) (k : SimplexCategoryᵒᵖ)
    (w : SSet.OpenCube.{u} p k) :
    (((circleSmashPow.{u} p).right.ρ γ : SSet.sphereLevel.{u} p ⟶ SSet.sphereLevel.{u} p)).app k
        (some w) = some ⟨fun i => w.1 (γ.symm i), fun i => w.2 (γ.symm i)⟩ :=
  (dif_pos (fun i => w.2 (γ.symm i)) : SSet.OpenCube.normalize (fun i => w.1 (γ.symm i)) = _)

end PointedSSet

namespace SSet.SymmetricSpectrum.RingPrep

noncomputable section

open SSet SSet.SymmetricSpectrum SSet.OpenCube
open FoundationalLemmas.SymmetricRing (blockShuffle_val blockSum_val blockShuffleTo_val sphere_act_some)

/-- On a non-base simplex of `Sⁿ`, `σ` appends an interior coordinate. -/
theorem sphere_σ_some {n : ℕ} {k : SimplexCategoryᵒᵖ} (x : OpenCube.{u} n k)
    (t : (Δ[1] : SSet.{u}).obj k) (ht : CubeInterior k t) :
    (sphereSpectrum.{u}.σ n).app k (some x, t) =
      some ⟨Fin.snoc (α := fun _ => _) x.1 t, Fin.lastCases (by rw [Fin.snoc_last]; exact ht)
        (fun j => by rw [Fin.snoc_castSucc]; exact x.2 j)⟩ := by
  change OpenCube.normalize (Fin.snoc (α := fun _ => _) x.1 t) = _
  rw [OpenCube.normalize, dif_pos]

/-- `Fin.append` read on values. -/
theorem append_val {α : Type*} {n m k : ℕ} (h : n + m = k) (a : Fin n → α) (b : Fin m → α)
    (i : Fin k) : Fin.append a b (Fin.cast h.symm i) =
      if hi : (i : ℕ) < n then a ⟨i, hi⟩ else b ⟨i - n, by omega⟩ := by
  subst h
  refine Fin.addCases (fun c => ?_) (fun c => ?_) i
  · rw [Fin.cast_eq_self, Fin.append_left, dif_pos (by simp)]
    rfl
  · rw [Fin.cast_eq_self, Fin.append_right, dif_neg (by simp)]
    congr 1
    ext
    simp

/-- `Fin.snoc` read on values. -/
theorem snoc_val {α : Type*} {n : ℕ} (a : Fin n → α) (t : α) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ => α) a t i = if hi : (i : ℕ) < n then a ⟨i, hi⟩ else t := by
  refine Fin.lastCases ?_ (fun c => ?_) i
  · rw [Fin.snoc_last, dif_neg (by simp)]
  · rw [Fin.snoc_castSucc, dif_pos (by simp)]
    rfl

/-- A tuple with a boundary coordinate normalizes to the basepoint. -/
theorem normalize_none {n : ℕ} {k : SimplexCategoryᵒᵖ} (v : Fin n → (Δ[1] : SSet.{u}).obj k)
    (h : ¬ ∀ i, CubeInterior k (v i)) : normalize v = none := dif_neg h

/-- Concatenation with the basepoint is the basepoint. -/
theorem mul_none {n m p : ℕ} (h : n + m = p) {k : SimplexCategoryᵒᵖ}
    (x : Option (OpenCube.{u} n k)) : mul h x (none : Option (OpenCube.{u} m k)) = none := by
  cases x <;> rfl

/-- `σ(v, t)` is the basepoint when the circle coordinate `t` lies on `∂Δ[1]`. -/
theorem sphere_σ_none {n : ℕ} {j : SimplexCategoryᵒᵖ} (v : OpenCube.{u} n j)
    (t : (Δ[1] : SSet.{u}).obj j) (ht : ¬ CubeInterior j t) :
    (sphereSpectrum.{u}.σ n).app j (some v, t) = none := by
  change normalize _ = none
  exact normalize_none _ fun h => ht (by simpa only [Fin.snoc_last] using h (Fin.last n))

/-- The right bilinearity law of the concatenation `μ : (S, S) → S`. -/
theorem sphereLevelμ_σ_right (p q : ℕ) :
    (sphereSpectrum.{u}.X p ◁ sphereSpectrum.{u}.σ q) ≫
        sphereLevelμ.{u} p (q + 1) (p + q + 1) rfl =
      (α_ _ _ _).inv ≫ (sphereLevelμ.{u} p q (p + q) rfl ▷ Δ[1]) ≫
        sphereSpectrum.{u}.σ (p + q) := by
  refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨x, y, t⟩ => ?_)
  change mul rfl x ((sphereSpectrum.{u}.σ q).app j (y, t)) =
    (sphereSpectrum.{u}.σ (p + q)).app j (mul rfl x y, t)
  cases x with
  | none => rfl
  | some v =>
    cases y with
    | none => rfl
    | some w =>
      by_cases ht : CubeInterior j t
      · rw [sphere_σ_some w t ht]
        change _ = (sphereSpectrum.{u}.σ (p + q)).app j (some (append rfl v w), t)
        rw [sphere_σ_some _ t ht]
        refine congrArg some (Subtype.ext (funext fun i => ?_))
        change Fin.append v.1 (Fin.snoc (α := fun _ => _) w.1 t) (Fin.cast _ i) =
          Fin.snoc (α := fun _ => _) (fun i => Fin.append v.1 w.1 (Fin.cast _ i)) t i
        simp only [Nat.add_eq, append_val, snoc_val]
        split_ifs <;> first | omega | rfl
      · rw [sphere_σ_none w t ht, mul_none]
        exact (sphere_σ_none (append rfl v w) t ht).symm

/-- The left bilinearity law (diagram (5.1)) of the concatenation `μ : (S, S) → S`. -/
theorem sphereLevelμ_σ_left (p q : ℕ) :
    (sphereLevelμ.{u} p q (p + q) rfl ▷ Δ[1]) ≫ sphereSpectrum.{u}.σ (p + q) =
      (α_ _ _ _).hom ≫ (sphereSpectrum.{u}.X p ◁ lift (snd _ _) (fst _ _)) ≫ (α_ _ _ _).inv ≫
        (sphereSpectrum.{u}.σ p ▷ sphereSpectrum.{u}.X q) ≫
          sphereLevelμ.{u} (p + 1) q (p + q + 1) (Nat.add_right_comm p 1 q) ≫
            (sphereSpectrum.{u}.act (p + q + 1) (Equiv.Perm.blockSum p (q + 1)
              (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)))).hom := by
  refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, y⟩, t⟩ => ?_)
  change (sphereSpectrum.{u}.σ (p + q)).app j (mul rfl x y, t) =
    (sphereSpectrum.{u}.act (p + q + 1) (Equiv.Perm.blockSum p (q + 1)
      (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)))).hom.app j
        (mul (Nat.add_right_comm p 1 q) ((sphereSpectrum.{u}.σ p).app j (x, t)) y)
  cases x with
  | none => rfl
  | some v =>
    cases y with
    | none =>
      generalize (sphereSpectrum.{u}.σ p).app j (some v, t) = z
      cases z <;> rfl
    | some w =>
      by_cases ht : CubeInterior j t
      · rw [sphere_σ_some v t ht]
        change (sphereSpectrum.{u}.σ (p + q)).app j (some (append rfl v w), t) = _
        rw [sphere_σ_some _ t ht]
        change _ = (sphereSpectrum.{u}.act (p + q + 1) _).hom.app j (some (append _ _ w))
        rw [sphere_act_some]
        refine congrArg some (Subtype.ext (funext fun i => ?_))
        obtain ⟨i, rfl⟩ := (Equiv.Perm.blockSum p (q + 1)
          (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q))).surjective i
        simp only [append, Equiv.symm_apply_apply]
        have hv := blockSum_val p (q + 1) 1
          (Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)) i
        simp only [Equiv.Perm.one_apply, blockShuffleTo_val] at hv
        generalize Equiv.Perm.blockSum p (q + 1)
          (1, Equiv.Perm.blockShuffleTo 1 q (q + 1) (Nat.add_comm 1 q)) i = c at hv ⊢
        rw [snoc_val, append_val (Nat.add_right_comm p 1 q)]
        simp only [append_val, snoc_val]
        split_ifs at hv ⊢ <;> first | omega | rfl |
          exact congrArg _ (Fin.ext (by simp only; omega))
      · rw [sphere_σ_none v t ht]
        change (sphereSpectrum.{u}.σ (p + q)).app j (some (append rfl v w), t) = _
        rw [sphere_σ_none _ t ht]
        rfl

/-- `lift id` is the identity of `Sⁿ`. -/
theorem lift_id {n : ℕ} {k : SimplexCategoryᵒᵖ} (x : Option (OpenCube.{u} n k)) :
    OpenCube.lift id x = x := by
  cases x with
  | none => rfl
  | some v => exact (dif_pos v.2 : normalize v.1 = Option.some ⟨v.1, v.2⟩)

/-- `lift G ∘ lift F = lift (G ∘ F)` when `G` reflects interior tuples. -/
theorem lift_lift {n n' n'' : ℕ} {k k' k'' : SimplexCategoryᵒᵖ}
    (F : (Fin n → (Δ[1] : SSet.{u}).obj k) → Fin n' → (Δ[1] : SSet.{u}).obj k')
    (G : (Fin n' → (Δ[1] : SSet.{u}).obj k') → Fin n'' → (Δ[1] : SSet.{u}).obj k'')
    (hG : ∀ v, (∀ j, CubeInterior k'' (G v j)) → ∀ i, CubeInterior k' (v i))
    (x : Option (OpenCube.{u} n k)) :
    OpenCube.lift G (OpenCube.lift F x) = OpenCube.lift (G ∘ F) x := by
  cases x with
  | none => rfl
  | some v =>
    by_cases h : ∀ i, CubeInterior k' (F v.1 i)
    · exact congrArg (OpenCube.lift G) (dif_pos h : normalize (F v.1) = Option.some ⟨F v.1, h⟩)
    · exact (congrArg (OpenCube.lift G) (dif_neg h : normalize (F v.1) = none)).trans
        (dif_neg fun h' => h (hG _ h') : normalize (G (F v.1)) = none).symm

/-- The iterated structure map of `S` appends the coordinates,
`σ^m(x, w) = (x, w₁, …, wₘ)`. -/
theorem sphere_iter (n : ℕ) (k : SimplexCategoryᵒᵖ) : ∀ m (x : (sphereLevel.{u} n).obj k) w,
    iterStructureMap sphereLevelσ n k m x w = OpenCube.lift (fun v => Fin.append v w) x := by
  have interior_of_snoc {n : ℕ} (v : Fin n → (Δ[1] : SSet.{u}).obj k)
      (t : (Δ[1] : SSet.{u}).obj k)
      (h : ∀ j, CubeInterior k (Fin.snoc (α := fun _ => _) v t j)) (i : Fin n) :
      CubeInterior k (v i) := by
    simpa only [Fin.snoc_castSucc] using h i.castSucc
  intro m
  induction m with
  | zero =>
    intro x w
    exact ((congrArg (OpenCube.lift · x) (funext fun v => funext fun i =>
      Fin.append_left v w i)).trans (lift_id x)).symm
  | succ m ih =>
    intro x w
    have e1 := congrArg (OpenCube.lift fun v => Fin.snoc (α := fun _ => _) v (w (Fin.last m)))
      (ih x (Fin.init w))
    have e2 := lift_lift (fun v => Fin.append v (Fin.init w))
      (fun v => Fin.snoc (α := fun _ => _) v (w (Fin.last m)))
      (interior_of_snoc (t := w (Fin.last m))) x
    exact e1.trans (e2.trans (congrArg (OpenCube.lift · x) (funext fun v =>
      (Fin.append_snoc v (Fin.init w) (w (Fin.last m))).symm.trans
        (congrArg (Fin.append v) (Fin.snoc_init_self w)))))

/-- The right unit law of `S`, `μ_{p,q}(x, v) = σ^q(x, v)`. -/
theorem sphere_mul_one (p q : ℕ) (k : SimplexCategoryᵒᵖ) (x : (sphereLevel.{u} p).obj k)
    (v : OpenCube.{u} q k) :
    mul rfl x (some v) = iterStructureMap sphereLevelσ p k q x v.1 := by
  rw [sphere_iter]
  cases x with
  | none => rfl
  | some u =>
    exact (dif_pos (append rfl u v).2 : normalize _ = _).symm

/-- The commutativity of `S`, `μ_{q,p}(y, x) = χ_{p,q} μ_{p,q}(x, y)`. -/
theorem sphere_mul_comm (p q : ℕ) (k : SimplexCategoryᵒᵖ) (x : (sphereLevel.{u} p).obj k)
    (y : (sphereLevel.{u} q).obj k) :
    mul (Nat.add_comm q p) y x =
      (sphereSpectrum.{u}.act (p + q) (Equiv.Perm.blockShuffle p q)).hom.app k (mul rfl x y) := by
  cases x with
  | none => cases y <;> rfl
  | some v =>
    cases y with
    | none => rfl
    | some w =>
      change some (append _ w v) = (sphereSpectrum.{u}.act (p + q) _).hom.app k
        (some (append rfl v w))
      rw [sphere_act_some]
      refine congrArg some (Subtype.ext (funext fun i => ?_))
      obtain ⟨i, rfl⟩ := (Equiv.Perm.blockShuffle p q).surjective i
      simp only [append, Equiv.symm_apply_apply]
      have hv := blockShuffle_val p q i
      generalize Equiv.Perm.blockShuffle p q i = c at hv ⊢
      rw [append_val (Nat.add_comm q p), append_val rfl]
      split_ifs at hv ⊢ <;> first | omega | exact congrArg _ (Fin.ext (by simp only; omega))

end

end SSet.SymmetricSpectrum.RingPrep

namespace SSet.SymmetricSpectrum

/-- The concatenation bimorphism `μ : (S, S) → S`, `μ_{p,q}(v, w) = (v, w)`, of the simplicial
sphere spectrum (the multiplication of the sphere ring spectrum).
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4.
See more: Schwede, Symmetric spectra, Example 1.8, §5.1.
Catalogue: ht-def-bimorphism-bilinear-morphism-of-spectra. -/
noncomputable def sphereMulBim_prepWitness :
    Bimorphism sphereSpectrum.{u} sphereSpectrum.{u} sphereSpectrum.{u} where
  b p q k h := sphereLevelμ p q k h
  base_left p q k h := SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_base_left p q k h
  base_right p q k h := SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_base_right p q k h
  equivariant p q k h γ τ := SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_equivariant p q k h γ τ
  σ_right p q := RingPrep.sphereLevelμ_σ_right p q
  σ_left p q := RingPrep.sphereLevelμ_σ_left p q

/-- The sphere spectrum `S` as a symmetric ring spectrum: multiplication the concatenation
bimorphism `(S, S) → S`, unit the identity `S → S`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4, §5.3.
See more: Schwede, Symmetric spectra, Example 1.8.
Catalogue: ht-def-symmetric-ring-spectrum. -/
noncomputable def sphereSmashMonoid_prepWitness : SmashMonoid.{u} where
  X := sphereSpectrum.{u}
  mul := sphereMulBim_prepWitness
  one := 𝟙 sphereSpectrum.{u}
  mul_assoc p q r := SSet.SymmetricRingSpectrum.sphereSpectrum.{u}.μ_assoc p q r
  mul_one p q k x v := RingPrep.sphere_mul_one p q k x v
  one_mul p q k x v := (RingPrep.sphere_mul_comm p q k x (some v)).trans
    (congrArg (fun z => (sphereSpectrum.{u}.act (p + q) (Equiv.Perm.blockShuffle p q)).hom.app k z)
      (RingPrep.sphere_mul_one p q k x v))

/-- The sphere spectrum `S` as a commutative symmetric ring spectrum: concatenation of
coordinates commutes with the twist up to the shuffle `χ_{p,q}`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Example 1.2.4, §5.3.
See more: Schwede, Symmetric spectra, Example 1.8.
Catalogue: ht-def-commutative-symmetric-ring-spectrum. -/
noncomputable def sphereCommMonoid_prepWitness : CommSmashMonoid.{u} where
  toSmashMonoid := sphereSmashMonoid_prepWitness.{u}
  mul_comm p q := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x, y⟩ =>
    RingPrep.sphere_mul_comm p q k x y)

/-- The sphere ring spectrum is not degenerate: in level `0` the product of the non-base vertex
of `S⁰` with itself is not the basepoint. -/
theorem sphereSmashMonoid_prepWitness_mul_ne_base :
    (sphereSmashMonoid_prepWitness.{u}.mul.b 0 0 0 rfl).app (Opposite.op ⦋0⦌)
      ⟨some ⟨Fin.elim0, fun i => i.elim0⟩, some ⟨Fin.elim0, fun i => i.elim0⟩⟩ ≠
        (sphereSmashMonoid_prepWitness.{u}.X.base 0).app (Opposite.op ⦋0⦌) PUnit.unit :=
  Option.some_ne_none _

end SSet.SymmetricSpectrum

namespace SSet.SymmetricSpectrum

/-- A bimorphism out of a pair whose first spectrum is a point in every level takes only the
basepoint as a value. -/
theorem Bimorphism.eq_base_of_subsingleton_left {X Y Z : SSet.SymmetricSpectrum.{u}}
    (b : Bimorphism X Y Z) (hX : ∀ n j, Subsingleton ((X.X n).obj j)) (p q k : ℕ) (h : p + q = k)
    (j : SimplexCategoryᵒᵖ) (z : (X.X p ⊗ Y.X q).obj j) :
    (b.b p q k h).app j z = (Z.base k).app j PUnit.unit := by
  obtain ⟨x, y⟩ := z
  rw [(hX p j).elim x ((X.base p).app j PUnit.unit)]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (b.base_left p q k h) j) ⟨PUnit.unit, y⟩

/-- A bimorphism out of a pair whose second spectrum is a point in every level takes only the
basepoint as a value. -/
theorem Bimorphism.eq_base_of_subsingleton_right {X Y Z : SSet.SymmetricSpectrum.{u}}
    (b : Bimorphism X Y Z) (hY : ∀ n j, Subsingleton ((Y.X n).obj j)) (p q k : ℕ) (h : p + q = k)
    (j : SimplexCategoryᵒᵖ) (z : (X.X p ⊗ Y.X q).obj j) :
    (b.b p q k h).app j z = (Z.base k).app j PUnit.unit := by
  obtain ⟨x, y⟩ := z
  rw [(hY q j).elim y ((Y.base q).app j PUnit.unit)]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (b.base_right p q k h) j) ⟨x, PUnit.unit⟩

/-- Level zero of a smash monoid is a monoid in every simplicial degree: its product is
associative. -/
theorem SmashMonoid.mul_assoc_level_zero (M : SmashMonoid.{u}) (j : SimplexCategoryᵒᵖ)
    (x y z : (M.X.X 0).obj j) :
    (M.mul.b 0 0 0 rfl).app j ⟨(M.mul.b 0 0 0 rfl).app j ⟨x, y⟩, z⟩ =
      (M.mul.b 0 0 0 rfl).app j ⟨x, (M.mul.b 0 0 0 rfl).app j ⟨y, z⟩⟩ :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (M.mul_assoc 0 0 0) j) ⟨⟨x, y⟩, z⟩

/-- Concatenation of coordinates `Sᵖ ∧ S^q → S^{p+q}` is a bimorphism `(S, S) → S`. -/
theorem exists_bimorphism_concat :
    ∃ b : Bimorphism sphereSpectrum.{u} sphereSpectrum.{u} sphereSpectrum.{u},
      ∀ p q k h, b.b p q k h = sphereLevelμ.{u} p q k h :=
  ⟨sphereMulBim_prepWitness, fun _ _ _ _ => rfl⟩

/-- The sphere spectrum is a smash monoid with concatenation as product and the identity as
unit. -/
theorem exists_smashMonoid_concat :
    ∃ M : SmashMonoid.{u}, M.X = sphereSpectrum.{u} ∧
      (∀ p q k h, HEq (M.mul.b p q k h) (sphereLevelμ.{u} p q k h)) ∧
        ∀ n, HEq (M.one.app n) (𝟙 (sphereSpectrum.{u}.X n)) :=
  ⟨sphereSmashMonoid_prepWitness, rfl, fun _ _ _ _ => HEq.rfl, fun _ => HEq.rfl⟩

end SSet.SymmetricSpectrum

namespace SSet.SymmetricSpectrum

open FoundationalLemmas.SymmetricRing in
/-- The sphere spectrum is a unit on the right: restricting a bimorphism `(X, S) → Z` to the
non-base vertex of `S⁰` is a bijection onto the morphisms `X → Z`. -/
theorem Bimorphism.exists_equiv_hom_sphere (X Z : SSet.SymmetricSpectrum.{u}) :
    ∃ e : Bimorphism X sphereSpectrum.{u} Z ≃ (X ⟶ Z), ∀ b p j x,
      ((e b).app p).app j x = (b.b p 0 p rfl).app j ⟨x, some (openCubeZero j)⟩ :=
  ⟨bimorphismSphereEquiv, toHom_app⟩

open FoundationalLemmas.SymmetricRing in
/-- The two entries of a bimorphism can be exchanged, by `(y, x) ↦ χ_{p,q} b_{p,q}(x, y)`, and
this is a bijection. -/
theorem Bimorphism.exists_equiv_flip (X Y Z : SSet.SymmetricSpectrum.{u}) :
    ∃ e : Bimorphism X Y Z ≃ Bimorphism Y X Z, ∀ b p q j x y,
      ((e b).b q p (p + q) (Nat.add_comm q p)).app j ⟨y, x⟩ =
        (Z.act (p + q) (Equiv.Perm.blockShuffleTo p q (p + q) rfl)).hom.app j
          ((b.b p q (p + q) rfl).app j ⟨x, y⟩) :=
  ⟨bimorphismSymm, fun _ _ _ _ _ _ => rfl⟩

open FoundationalLemmas.SymmetricRing in
/-- A bimorphism `(S, S) → S` that is non-trivial in bidegree `(0, 0)` is non-trivial in bidegree
`(1, 0)`: the second bilinearity law ties the bidegrees together. -/
theorem Bimorphism.one_zero_ne_base
    (b : Bimorphism sphereSpectrum.{u} sphereSpectrum.{u} sphereSpectrum.{u})
    (j : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{u}).obj j) (ht : CubeInterior j t)
    (h : (b.b 0 0 0 rfl).app j ⟨some (openCubeZero j), some (openCubeZero j)⟩ ≠ none) :
    (b.b 1 0 1 rfl).app j ⟨some ⟨fun _ => t, fun _ => ht⟩, some (openCubeZero j)⟩ ≠ none :=
  app_one_zero_ne_base b j t ht h

open FoundationalLemmas.SymmetricRing in
/-- Monoids for the smash product are the same as ring spectra given by products, two unit maps
and centrality, with unchanged levels and products. -/
theorem SmashMonoid.exists_equiv_ringSpectrum :
    ∃ e : SSet.SymmetricRingSpectrum.{u} ≃ SmashMonoid.{u},
      ∀ R, (e R).X.X = R.R ∧ HEq (e R).mul.b R.μ :=
  ⟨ringSpectrumEquiv, fun _ => ⟨rfl, HEq.rfl⟩⟩

open FoundationalLemmas.SymmetricRing in
/-- Not every smash monoid underlies a commutative one: the monoid ring of `Σ₃` does not. -/
theorem SmashMonoid.exists_not_comm :
    ∃ M : SmashMonoid.{0}, ∀ C : CommSmashMonoid.{0}, C.toSmashMonoid ≠ M :=
  exists_smashMonoid_not_mul_comm.imp fun _ hM C hC => hM (hC ▸ C.mul_comm)

end SSet.SymmetricSpectrum

namespace SSet.SymmetricSpectrum

open FoundationalLemmas.SymmetricRing in
/-- A product that commutes in level `0` does not make a smash monoid commutative: the twist
matters in every bidegree. -/
theorem CommSmashMonoid.exists_commutes_in_level_zero_only :
    ∃ M : SmashMonoid.{0},
      (∀ (j : SimplexCategoryᵒᵖ) (x y : (M.X.X 0).obj j),
        (M.mul.b 0 0 0 rfl).app j ⟨x, y⟩ = (M.mul.b 0 0 0 rfl).app j ⟨y, x⟩) ∧
      ∀ C : CommSmashMonoid.{0}, C.toSmashMonoid ≠ M :=
  FoundationalLemmas.SymmetricRing.exists_commutes_in_level_zero_only

/-- The unit is multiplicative: `μ(ι x, ι v) = ι (x, v)`, where `(x, v)` is the iterated
suspension in the sphere spectrum. -/
theorem SmashMonoid.one_multiplicative (M : SmashMonoid.{u}) (p q : ℕ) (k : SimplexCategoryᵒᵖ)
    (x : (sphereLevel.{u} p).obj k) (v : OpenCube.{u} q k) :
    (M.mul.b p q (p + q) rfl).app k ⟨(M.one.app p).app k x, (M.one.app q).app k (some v)⟩ =
      (M.one.app (p + q)).app k (iterStructureMap sphereSpectrum.{u}.σ p k q x v.1) := by
  rw [M.mul_one]
  have h : ∀ (q : ℕ) (w : Fin q → (Δ[1] : SSet.{u}).obj k),
      iterStructureMap M.X.σ p k q ((M.one.app p).app k x) w =
        (M.one.app (p + q)).app k (iterStructureMap sphereSpectrum.{u}.σ p k q x w) := by
    intro q
    induction q with
    | zero => intro w; rfl
    | succ q ih =>
      intro w
      exact (congrArg (fun z => (M.X.σ (p + q)).app k ⟨z, w (Fin.last q)⟩) (ih (Fin.init w))).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (M.one.σ (p + q)) k)
          ⟨iterStructureMap sphereSpectrum.{u}.σ p k q x (Fin.init w), w (Fin.last q)⟩).symm
  exact h q v.1

/-- At `(p, q) = (0, 2)` on simplices: suspending `b(x, y)` is `b(σ(x, t), y)` with the circle
coordinate moved from the front to the end by the `3`-cycle `(1 2)(0 1)`. -/
theorem Bimorphism.σ_left_zero_two {X Y Z : SSet.SymmetricSpectrum.{u}} (b : Bimorphism X Y Z)
    (j : SimplexCategoryᵒᵖ) (x : (X.X 0).obj j) (y : (Y.X 2).obj j)
    (t : (Δ[1] : SSet.{u}).obj j) :
    (Z.σ 2).app j ⟨(b.b 0 2 2 rfl).app j ⟨x, y⟩, t⟩ =
      (Z.act 3 (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1)).hom.app j
        ((b.b 1 2 3 rfl).app j ⟨(X.σ 0).app j ⟨x, t⟩, y⟩) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (b.σ_left 0 2) j) ⟨⟨x, y⟩, t⟩
  have hs : Equiv.Perm.blockSum 0 3 (1, Equiv.Perm.blockShuffleTo 1 2 3 (Nat.add_comm 1 2)) =
      Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 :=
    Equiv.ext fun i => by fin_cases i <;> rfl
  rw [hs] at h
  exact h

/-- The sphere spectrum is a commutative smash monoid with concatenation as product. -/
theorem exists_commSmashMonoid_concat :
    ∃ M : CommSmashMonoid.{u}, M.X = sphereSpectrum.{u} ∧
      ∀ p q k h, HEq (M.mul.b p q k h) (sphereLevelμ.{u} p q k h) :=
  ⟨sphereCommMonoid_prepWitness, rfl, fun _ _ _ _ => HEq.rfl⟩

end SSet.SymmetricSpectrum
