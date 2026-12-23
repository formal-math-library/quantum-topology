import Canon.HigherFusion.FusionTwo.GradedTwoVect.Cocycle
import Canon.Lemmas.StatementNotions.Supercohomology.GroupClass
import Canon.StatementNotions.Supercohomology

/-!
# Ordinary cocycles as supercohomology classes

The phases of a supercohomology cocycle whose Majorana layer and fermion layer vanish are an
ordinary cocycle with values in `ℂˣ`.  So every 4-cocycle of the quotient `G/ε` of a finite
supergroup `(G, ε)` has a class in the twisted equivariant supercohomology of `BG`.

## Main definitions

* `FurtherNotions.ordinaryClass S α hα`: the supercohomology class of an ordinary cocycle `α`.
-/

open CategoryTheory Simplicial Opposite HigherFusion HigherCat StatementNotions
  StatementNotions.Supercocycle

namespace FurtherNotions

section Supercocycle

variable {Q ι : Type} [Group Q] {α : (Fin 4 → Q) → ℂˣ} (hα : IsNormalizedCocycle α)

/-- The supercohomology cocycle on the simplex with vertices `ι` whose phases are the values of an
ordinary cocycle at the quotients of successive elements `v i`, with trivial Majorana and fermion
layers and any trivialisation of its twist. -/
def ordinarySupercocycle (γ : ι → ι → ZMod 2) (v : ι → Q) : Supersimplex ι where
  twistCocycle := twist γ
  parity := γ
  twistCocycle_eq := rfl
  majorana _ _ _ := 0
  fermion _ _ _ _ := 0
  phase i j k l m := α ![v i / v j, v j / v k, v k / v l, v l / v m]
  phase_mem _ _ _ _ _ := Subgroup.mem_top _
  twist_coboundary := twist_closed γ
  majorana_coboundary _ _ _ _ := by simp
  fermion_coboundary _ _ _ _ _ := by simp [fermionCoboundary]
  phase_coboundary i j k l m n := by
    have h := hα.cocycle_eq (v i / v j) (v j / v k) (v k / v l) (v l / v m) (v m / v n)
    simp only [div_mul_div_cancel] at h
    have h' : phaseCoboundary (twist γ) (fun _ _ _ _ => 0)
        (fermionCoboundary (twist γ) fun _ _ _ => 0) i j k l m n = 1 := by
      simp [phaseCoboundary, cupOneSelf, cupTwo, fermionCoboundary]
    rw [h', div_eq_one, div_mul_eq_mul_div, div_eq_iff_eq_mul, div_mul_eq_mul_div,
      div_mul_eq_mul_div, div_eq_iff_eq_mul, ← h]

theorem ordinarySupercocycle_congr {γ δ : ι → ι → ZMod 2} {v w : ι → Q} (h : γ = δ)
    (h' : ∀ i j, v i / v j = w i / w j) :
    ordinarySupercocycle hα γ v = ordinarySupercocycle hα δ w := by
  refine Supersimplex.ext h rfl rfl ?_
  funext i j k l m
  simp only [ordinarySupercocycle, h']

end Supercocycle

variable (S : FiniteSupergroup.{0})

/-- The central element `ε` generates a normal subgroup. -/
instance : (Subgroup.zpowers S.parity).Normal where
  conj_mem x hx g := by
    obtain ⟨n, rfl⟩ := hx
    have h := Subgroup.mem_center_iff.1 (Subgroup.zpow_mem _ S.parity_mem_center n) g
    exact ⟨n, by simp only [h, mul_inv_cancel_right]⟩

section Quotient

variable {S}

/-- The element of `G/ε` on the edge of a simplex of `BG` from its first vertex to a given one. -/
def quotientElement {n : SimplexCategoryᵒᵖ} (σ : (classifyingSuperspace S).X.obj n)
    (i : Fin (n.unop.len + 1)) : S.carrier ⧸ Subgroup.zpowers S.parity :=
  QuotientGroup.mk (vertexElement (θ := parityInvolution S) σ i)

theorem quotientElement_map {m n : SimplexCategoryᵒᵖ} (φ : m ⟶ n)
    (σ : (classifyingSuperspace S).X.obj m) (i j : Fin (n.unop.len + 1)) :
    quotientElement ((classifyingSuperspace S).X.map φ σ) i /
        quotientElement ((classifyingSuperspace S).X.map φ σ) j =
      quotientElement σ (φ.unop.toOrderHom i) / quotientElement σ (φ.unop.toOrderHom j) := by
  have h (i) : quotientElement ((classifyingSuperspace S).X.map φ σ) i =
      quotientElement σ (φ.unop.toOrderHom i) / quotientElement σ (φ.unop.toOrderHom 0) :=
    congrArg QuotientGroup.mk ((vertexElement_map (θ := parityInvolution S) φ σ i).trans
      (div_eq_mul_inv _ _).symm)
  rw [h, h, div_div_div_cancel_right]

theorem quotientElement_smul {n : SimplexCategoryᵒᵖ} (z : BZTwo.{0}.X.obj n)
    (σ : (classifyingSuperspace S).X.obj n) (i : Fin (n.unop.len + 1)) :
    quotientElement (smulApp BZTwo.X (classifyingSuperspace S).X z σ) i = quotientElement σ i := by
  refine (congrArg QuotientGroup.mk (vertexElement_smul (θ := parityInvolution S) (ε := S.parity)
    rfl z σ i)).trans ?_
  rw [QuotientGroup.mk_mul]
  split_ifs
  · exact one_mul _
  · rw [(QuotientGroup.eq_one_iff S.parity).2 (Subgroup.mem_zpowers _)]
    exact one_mul _

end Quotient

/-- The class in `SH⁴_{Bℤ/2}(BG)`, modulo the classes of the point, of an ordinary cocycle `α` of
degree four of the group `G/ε` with values in `ℂˣ`, for a finite supergroup `(G, ε)`.  It is
represented by the map of superspaces whose cocycles have the values of `α` as phases and trivial
Majorana and fermion layers.  If `ε = 1`, these are all the classes.

See more: johnson-freyd-classification-topological-orders p.29
Convention: the phase of a simplex of `BG` with the elements `g₀`, …, `g₄` at its vertices is the value of `α` at the quotients `g₀/g₁`, …, `g₃/g₄`; the twist has its tautological trivialisation. -/
noncomputable def ordinaryClass (α : (Fin 4 → S.carrier ⧸ Subgroup.zpowers S.parity) → ℂˣ)
    (hα : IsNormalizedCocycle α) : SupercohomologyModPoint S :=
  QuotientAddGroup.mk (SSet.π₀.mk
    (⟨{ app := fun c b => ↾fun p => ordinarySupercocycle hα ((zeroMap _).1.app c b p).parity
          (quotientElement p.2)
        naturality := fun {c d} θ b => by
          ext p
          exact ordinarySupercocycle_congr hα (congrArg (fun f => Supersimplex.parity (f p))
            ((zeroMap (classifyingSuperspace S)).1.naturality θ b)) (quotientElement_map θ p.2) },
      fun c b z p => (ordinarySupercocycle_congr hα (congrArg Supersimplex.parity
          ((zeroMap (classifyingSuperspace S)).2 c b z p)) fun i j =>
        congrArg₂ (· / ·) (quotientElement_smul z p.2 i) (quotientElement_smul z p.2 j)).trans
          (Supersimplex.ext rfl rfl rfl rfl)⟩ :
      (Superspace.mapSpace (classifyingSuperspace S) supercohomologySpace) _⦋0⦌))

end FurtherNotions
