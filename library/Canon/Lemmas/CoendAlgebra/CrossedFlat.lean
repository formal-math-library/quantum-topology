import Canon.Lemmas.CoendAlgebra.CrossedCharacter
import Canon.Lemmas.CoendAlgebra.CrossedCrossing
import Canon.Lemmas.CoendAlgebra.CrossedTorus
import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern

/-!
# The flat points of the tensor powers of the coend of crossed sets

A point of the `n`-th tensor power of the coend of crossed `G`-sets is flat when all its bases
are `1`: it is a tuple of `n` elements of `G`, of degree `1`.  When the crossings of a gluing
pattern exchange such points, the product of two flat points is defined only when they are equal,
and is then that point: on flat points the algebra is that of functions on `Gⁿ`.

## Main statements

* `CategoryTheory.CrossedRel.rel_tensorPowMul_flatPt`: the product of flat points.
* `CategoryTheory.CrossedRel.rel_tensorPowUnit_iff`: the unit is the sum of the flat points.
* `CategoryTheory.CrossedRel.flatBack`: the matrix of a loop run backwards, on flat points.
-/

open CategoryTheory MonoidalCategory BraidedCategory MomentMapModels MonObj

namespace CategoryTheory.CrossedRel

variable {G : Type} [Group G]

/-- The point with bases `1` and moves `c` of a tensor power of the coend. -/
def flatPt : (n : ℕ) → (Fin n → G) → (GluingPattern.tensorPow (coend G) n).α
  | 0, _ => PUnit.unit
  | n + 1, c => ((flatPt n fun i => c i.castSucc), ⟨1, c (Fin.last n)⟩)

theorem twist_flat (a : G) : (⟨1, a⟩ : CoendPt G).twist = 1 := by simp [CoendPt.twist]

theorem flatPt_injective : ∀ n, Function.Injective (flatPt (G := G) n)
  | 0 => fun _ _ _ => funext fun i => i.elim0
  | n + 1 => fun c d h => funext fun i => by
    obtain ⟨h₁, h₂⟩ := _root_.Prod.mk.inj h
    induction i using Fin.lastCases with
    | last => exact congrArg CoendPt.move h₂
    | cast i => exact congrFun (flatPt_injective n h₁) i

theorem deg_flatPt : ∀ (n : ℕ) (c : Fin n → G),
    (GluingPattern.tensorPow (coend G) n).deg (flatPt n c) = 1
  | 0, _ => rfl
  | n + 1, c => by
    show (GluingPattern.tensorPow (coend G) n).deg (flatPt n fun i => c i.castSucc) *
      CoendPt.twist (G := G) ⟨1, c (Fin.last n)⟩ = 1
    rw [deg_flatPt n, twist_flat, _root_.mul_one]

theorem smul_flatPt (g : G) : ∀ (n : ℕ) (c : Fin n → G),
    g • flatPt n c = flatPt n fun i => g * c i * g⁻¹
  | 0, _ => rfl
  | n + 1, c => by
    refine _root_.Prod.ext (smul_flatPt g n _) (CoendPt.ext ?_ rfl)
    show g * 1 * g⁻¹ = 1
    group

/-- A crossing of flat points exchanges them. -/
def FlipsFlat (c : coend G ⊗ coend G ⟶ coend G ⊗ coend G) : Prop :=
  ∀ (a b : G) (q : CoendPt G × CoendPt G),
    Hom.rel c ((⟨1, a⟩, ⟨1, b⟩) : CoendPt G × CoendPt G) q ↔ q = (⟨1, b⟩, ⟨1, a⟩)

theorem flipsFlat_linkedCrossing [∀ X : CrossedRel G, (tensorLeft X).IsLeftAdjoint] :
    FlipsFlat (crossedCoend G).linkedCrossing.hom := fun a b q => by
  refine (rel_of_isLinkedCrossing (L := (crossedCoend G).linkedCrossing)
    (fun V W _ _ => (crossedCoend G).ι_linkedCrossing_hom V W) _ _ q).trans ?_
  rw [show linkedPt (⟨1, a⟩ : CoendPt G) ⟨1, b⟩ = (⟨1, b⟩, ⟨1, a⟩) by
    refine _root_.Prod.ext (CoendPt.ext ?_ ?_) (CoendPt.ext ?_ ?_) <;>
      simp [linkedPt, CoendPt.twist, CoendPt.target]]

theorem flipsFlat_braiding : FlipsFlat (β_ (coend G) (coend G)).hom := fun a b q => by
  refine (rel_braiding_hom _ _ _ _).trans ?_
  show (((⟨1, a⟩ : CoendPt G).twist • (⟨1, b⟩ : CoendPt G)), (⟨1, a⟩ : CoendPt G)) = q ↔ _
  rw [twist_flat, one_smul]
  exact ⟨Eq.symm, Eq.symm⟩

/-- A flat point passes a flat point unchanged. -/
theorem rel_passAcross_flatPt (c : ℕ → ℕ → (coend G ⊗ coend G ⟶ coend G ⊗ coend G)) (j : ℕ) :
    ∀ (k : ℕ), (∀ i < k, FlipsFlat (c i j)) → ∀ (a : G) (y : Fin k → G)
      (q : (GluingPattern.tensorPow (coend G) k).α × CoendPt G),
      Hom.rel (GluingPattern.passAcross c j k)
        ((⟨1, a⟩, flatPt k y) : CoendPt G × (GluingPattern.tensorPow (coend G) k).α) q ↔
        q = (flatPt k y, ⟨1, a⟩)
  | 0, _, a, y, ⟨u, q⟩ => by
    show Hom.rel ((ρ_ (coend G)).hom ≫ (λ_ (coend G)).inv) _ _ ↔ _
    constructor
    · rintro ⟨_, rfl, h⟩
      exact ((rel_leftUnitor_inv _ _ _).1 h).symm
    · intro h
      exact ⟨⟨1, a⟩, rfl, (rel_leftUnitor_inv _ _ _).2 h.symm⟩
  | k + 1, hc, a, y, ⟨⟨q₁, q₂⟩, q₃⟩ => by
    have ih := rel_passAcross_flatPt c j k (fun i hi => hc i (Nat.lt_succ_of_lt hi)) a
      (fun i => y i.castSucc)
    constructor
    · rintro ⟨_, rfl, ⟨⟨y', a'⟩, b⟩, ⟨h₁, hb⟩, _, rfl, ⟨y'', b', a''⟩, ⟨hy, h₂⟩, h₃⟩
      obtain ⟨rfl, rfl⟩ := _root_.Prod.mk.inj ((ih _).1 h₁)
      obtain rfl : (⟨1, y (Fin.last k)⟩ : CoendPt G) = b := hb
      obtain ⟨rfl, rfl⟩ := _root_.Prod.mk.inj ((hc k k.lt_succ_self _ _ _).1 h₂)
      obtain rfl : flatPt k (fun i => y i.castSucc) = y'' := hy
      exact h₃.symm
    · rintro h
      obtain ⟨h', rfl⟩ := _root_.Prod.mk.inj h
      obtain ⟨rfl, rfl⟩ := _root_.Prod.mk.inj h'
      exact ⟨((⟨1, a⟩, flatPt k fun i => y i.castSucc), ⟨1, y (Fin.last k)⟩), rfl,
        ((flatPt k fun i => y i.castSucc, ⟨1, a⟩), ⟨1, y (Fin.last k)⟩),
        ⟨(ih _).2 rfl, rfl⟩, _, rfl,
        (flatPt k fun i => y i.castSucc, ⟨1, y (Fin.last k)⟩, ⟨1, a⟩),
        ⟨rfl, (hc k k.lt_succ_self _ _ _).2 rfl⟩, rfl⟩

/-- The product of two flat points is defined when they are equal, and is then that point. -/
theorem rel_tensorPowMul_flatPt (c : ℕ → ℕ → (coend G ⊗ coend G ⟶ coend G ⊗ coend G)) :
    ∀ (k : ℕ), (∀ i j, i < j → j < k → FlipsFlat (c i j)) → ∀ (x y : Fin k → G)
      (q : (GluingPattern.tensorPow (coend G) k).α),
      Hom.rel (GluingPattern.tensorPowMul (fun _ => coendMul) c k)
        ((flatPt k x, flatPt k y) :
          (GluingPattern.tensorPow (coend G) k).α × (GluingPattern.tensorPow (coend G) k).α) q ↔
        x = y ∧ q = flatPt k x
  | 0, _, x, y, q => by
    show Hom.rel (λ_ (𝟙_ (CrossedRel G))).hom _ _ ↔ _
    exact ⟨fun _ => ⟨funext fun i => i.elim0, rfl⟩, fun _ => rfl⟩
  | k + 1, hc, x, y, ⟨q₁, q₂⟩ => by
    have hp := rel_passAcross_flatPt c k k (fun i hi => hc i k hi k.lt_succ_self)
      (x (Fin.last k)) (fun i => y i.castSucc)
    have ih := rel_tensorPowMul_flatPt c k (fun i j hi hj => hc i j hi (Nat.lt_succ_of_lt hj))
      (fun i => x i.castSucc)
    constructor
    · rintro ⟨_, rfl, ⟨x', y', u, v⟩, ⟨hx, _, rfl, ⟨⟨y'', u'⟩, v'⟩, ⟨h₁, hv⟩, h₂⟩, _, rfl, h₃, h₄⟩
      obtain ⟨rfl, rfl⟩ := _root_.Prod.mk.inj ((hp _).1 h₁)
      obtain rfl : (⟨1, y (Fin.last k)⟩ : CoendPt G) = v' := hv
      obtain ⟨rfl, h₂'⟩ := _root_.Prod.mk.inj h₂
      obtain ⟨rfl, rfl⟩ := _root_.Prod.mk.inj h₂'
      obtain rfl : flatPt k (fun i => x i.castSucc) = x' := hx
      obtain ⟨e, rfl⟩ := (ih _ _).1 h₃
      obtain ⟨e', rfl⟩ := (rel_coendMul _ _ _).1 h₄
      simp only [twist_flat, _root_.mul_one] at e'
      refine ⟨funext fun i => ?_, _root_.Prod.ext rfl (CoendPt.ext ?_ rfl)⟩
      · induction i using Fin.lastCases with
        | last => exact e'.symm
        | cast i => exact congrFun e i
      · show _ * _ * _ * _ = _
        simp [twist_flat, flatPt]
    · rintro ⟨rfl, h⟩
      obtain ⟨rfl, rfl⟩ := _root_.Prod.mk.inj h
      let x' := flatPt k fun i => x i.castSucc
      let a : CoendPt G := ⟨1, x (Fin.last k)⟩
      exact ⟨(x', a, x', a), rfl, (x', x', a, a),
        ⟨rfl, ((a, x'), a), rfl, ((x', a), a), ⟨(hp _).2 rfl, rfl⟩, rfl⟩,
        ((x', x'), a, a), rfl, (ih _ _).2 ⟨rfl, rfl⟩,
        (rel_coendMul _ _ _).2 ⟨by simp [a, twist_flat], CoendPt.ext
          (by simp [a, CoendPt.mul, twist_flat]) rfl⟩⟩

/-- The unit of a tensor power of the coend is the sum of the flat points. -/
theorem rel_tensorPowUnit_iff : ∀ (n : ℕ) (q : (GluingPattern.tensorPow (coend G) n).α),
    Hom.rel (GluingPattern.tensorPowUnit (crossedCoend G).one n) PUnit.unit q ↔
      ∃ c, q = flatPt n c
  | 0, _ => ⟨fun _ => ⟨Fin.elim0, rfl⟩, fun _ => rfl⟩
  | n + 1, ⟨q, b⟩ => by
    constructor
    · rintro ⟨⟨_, _⟩, -, h₁, h₂⟩
      obtain ⟨c, rfl⟩ := (rel_tensorPowUnit_iff n q).1 h₁
      obtain ⟨b, a⟩ := b
      obtain rfl : b = 1 := h₂
      refine ⟨Fin.snoc c a, _root_.Prod.ext (congrArg (flatPt n) ?_) (CoendPt.ext rfl ?_)⟩
      · funext i
        simp
      · exact (Fin.snoc_last (α := fun _ => G) a c).symm
    · rintro ⟨c, h⟩
      obtain ⟨rfl, rfl⟩ := _root_.Prod.mk.inj h
      exact ⟨(PUnit.unit, PUnit.unit), rfl, (rel_tensorPowUnit_iff n _).2 ⟨_, rfl⟩, rfl⟩

/-- On the free crossed set of degree `1`, the relation that carries `v` to `(cᵢ)⁻¹ v` over the
flat point `c`. -/
def flatBack (n : ℕ) (i : Fin n) : ((orbit (1 : G))ᘁ : CrossedRel G) ⊗ orbit (1 : G) ⟶
    GluingPattern.tensorPow (coend G) n :=
  (⟨fun p q => ∃ c, q = flatPt n c ∧ (c i)⁻¹ * p.1 = p.2,
    fun {p q} ⟨c, hq, _⟩ => by
      rw [hq, deg_flatPt]
      show ((orbit (1 : G)).deg p.1)⁻¹ * (orbit (1 : G)).deg p.2 = 1
      simp,
    fun g p q ⟨c, hq, h⟩ => by
      refine ⟨fun j => g * c j * g⁻¹, by rw [hq, smul_flatPt], ?_⟩
      show (g * c i * g⁻¹)⁻¹ * (g * (p.1 : G)) = g * (p.2 : G)
      rw [← h]
      group⟩ : Hom (((orbit (1 : G))ᘁ : CrossedRel G) ⊗ orbit (1 : G))
        (GluingPattern.tensorPow (coend G) n))

end CategoryTheory.CrossedRel
