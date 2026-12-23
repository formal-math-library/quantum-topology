import Canon.AlgebraicTopology.TQFT.Extended.ChiralHomology

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace E0AlgebraWidening

open SSet

/-- The product on `{0, 1, 2}`: `1 ⊗ y = y`, and `x ⊗ y = x` when `x` is `0` or `2`. It is
associative, unital with unit `1`, monotone in each variable, and not commutative. -/
def mulF (x y : Fin 3) : Fin 3 := if x = 1 then y else x

/-- The vertex `i` of `Δ²`. -/
abbrev vx (i : Fin 3) : (Δ[2] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

/-- `⊗ : Δ² × Δ² ⟶ Δ²`, the nerve of the monotone product `mulF` on `[2]`. -/
noncomputable def tensorMap : (Δ[2] : SSet.{u}) ⊗ Δ[2] ⟶ Δ[2] where
  app _ := ↾fun z => stdSimplex.objMk
    { toFun := fun i => mulF ((stdSimplex.objEquiv z.1).toOrderHom i)
        ((stdSimplex.objEquiv z.2).toOrderHom i)
      monotone' := fun i j hij => by
        have h : ∀ a a' b b' : Fin 3, a ≤ a' → b ≤ b' → mulF a b ≤ mulF a' b' := by decide
        exact h _ _ _ _ ((stdSimplex.objEquiv z.1).toOrderHom.monotone hij)
          ((stdSimplex.objEquiv z.2).toOrderHom.monotone hij) }

/-- The monoidal ∞-category `(Δ², mulF, 1)`: strict, so its associator and unitors are the
identity homotopies, which are invertible since every loop of `Δ²` is an identity edge. -/
noncomputable def leftZeroMonoidalData : MonoidalData (Δ[2] : SSet.{u}) :=
  have hloop : ∀ {x y : (Δ[2] : SSet.{u}) _⦋0⦌} (e : Edge x y), x = y →
      Nonempty e.InvStruct := by
    intro x y e h
    subst h
    have h₀ : e.edge 0 = x 0 := congrArg (fun z : (Δ[2] : SSet.{u}) _⦋0⦌ => z 0) e.src_eq
    have h₁ : e.edge 1 = x 0 := congrArg (fun z : (Δ[2] : SSet.{u}) _⦋0⦌ => z 0) e.tgt_eq
    obtain rfl : e = Edge.id x := by
      ext : 1
      apply stdSimplex.objEquiv.injective
      ext j : 3
      fin_cases j
      · exact h₀
      · exact h₁
    exact ⟨Edge.InvStruct.invStructId x⟩
  have hassoc : (α_ (Δ[2] : SSet.{u}) Δ[2] Δ[2]).inv ≫ tensorMap ▷ Δ[2] ≫ tensorMap =
      Δ[2] ◁ tensorMap ≫ tensorMap := by
    have h : ∀ a b c : Fin 3, mulF (mulF a b) c = mulF a (mulF b c) := by decide
    ext n x
    obtain ⟨n⟩ := n
    induction n using SimplexCategory.rec with | _ n => ?_
    ext i
    apply congrArg Fin.val
    exact h _ _ _
  have hleft : lift (const (vx 1)) (𝟙 _) ≫ tensorMap.{u} = 𝟙 _ := by
    have h : ∀ a : Fin 3, mulF 1 a = a := by decide
    ext n x
    obtain ⟨n⟩ := n
    induction n using SimplexCategory.rec with | _ n => ?_
    ext i
    apply congrArg Fin.val
    exact h _
  have hright : lift (𝟙 _) (const (vx 1)) ≫ tensorMap.{u} = 𝟙 _ := by
    have h : ∀ a : Fin 3, mulF a 1 = a := by decide
    ext n x
    obtain ⟨n⟩ := n
    induction n using SimplexCategory.rec with | _ n => ?_
    ext i
    apply congrArg Fin.val
    exact h _
  { tensor := tensorMap
    unit := vx 1
    associator := RelativeMorphism.Homotopy.ofEq (congrArg RelativeMorphism.botEquiv.symm hassoc)
    leftUnitor := RelativeMorphism.Homotopy.ofEq (congrArg RelativeMorphism.botEquiv.symm hleft)
    rightUnitor :=
      RelativeMorphism.Homotopy.ofEq (congrArg RelativeMorphism.botEquiv.symm hright)
    invertible := ⟨fun _ => hloop _ (by rw [hassoc]), fun _ => hloop _ (by rw [hleft]),
      fun _ => hloop _ (by rw [hright])⟩ }

/-- `(Δ², mulF, 1)` has no braiding homotopy `b ⊗ a → a ⊗ b`, invertible or not: its
component at `(0, 2)` would be an edge `2 ⊗ 0 = 2 → 0 = 0 ⊗ 2` of `Δ²`. Such a homotopy is the
`braiding` field of the library's first-order symmetric structure `MonoidalData.SymmetricData`,
so `(Δ², mulF, 1)` carries none (not proved here). -/
theorem isEmpty_braiding :
    IsEmpty (SSet.Homotopy (lift (snd _ _) (fst _ _) ≫ (leftZeroMonoidalData.{u}).tensor)
      (leftZeroMonoidalData.{u}).tensor) := by
  refine ⟨fun H => ?_⟩
  have e := H.component (vx 0, vx 2)
  have h₀ : e.edge 0 = (2 : Fin 3) :=
    congrArg (fun z : (Δ[2] : SSet.{u}) _⦋0⦌ => z 0) e.src_eq
  have h₁ : e.edge 1 = (0 : Fin 3) :=
    congrArg (fun z : (Δ[2] : SSet.{u}) _⦋0⦌ => z 0) e.tgt_eq
  have hle : e.edge 0 ≤ e.edge 1 :=
    (stdSimplex.objEquiv e.edge).toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
  have h2 : (2 : Fin 3) ≤ 0 := h₀.symm.le.trans (hle.trans h₁.le)
  exact absurd h2 (by decide)

end E0AlgebraWidening
