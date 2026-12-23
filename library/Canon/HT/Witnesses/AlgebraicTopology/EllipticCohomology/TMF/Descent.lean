import Canon.AlgebraicTopology.EllipticCohomology.TMF.Descent
import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Algebra.Category.Grp.Zero

noncomputable section

universe u

open CategoryTheory Opposite TopPair

namespace HT.Witnesses.AlgebraicTopology.EllipticCohomology.TMF.Descent

/-- Singular `n`-simplices of a space. -/
abbrev Simplices (n : ℕ) (X : TopCat.{u}) : Type u :=
  (TopCat.toSSet.obj X).obj (op (SimplexCategory.mk n))

/-- Push a singular simplex forward along a map. -/
abbrev push (n : ℕ) {X Y : TopCat.{u}} (f : X ⟶ Y) : Simplices n X → Simplices n Y :=
  (TopCat.toSSet.map f).app (op (SimplexCategory.mk n))

/-- Relative singular `n`-cochains `Cⁿ(X, Y; ℤ)`: integer functions on singular `n`-simplices of
`X` vanishing on simplices of `Y`. -/
def relCochains (n : ℕ) (P : TopPair.{u}) : AddSubgroup (Simplices n P.fst → ULift.{u} ℤ) where
  carrier := {φ | ∀ σ : Simplices n P.snd, φ (push n P.map σ) = 0}
  zero_mem' _ := rfl
  add_mem' ha hb σ := by simp [ha σ, hb σ]
  neg_mem' ha σ := by simp [ha σ]

lemma push_comp (n : ℕ) {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (σ : Simplices n X) :
    push n (f ≫ g) σ = push n g (push n f σ) := by
  simp [push, Functor.map_comp]

lemma push_id (n : ℕ) (X : TopCat.{u}) (σ : Simplices n X) : push n (𝟙 X) σ = σ := by
  simp [push]

/-- Pull back a relative cochain along a map of pairs. -/
def relCochainsMap (n : ℕ) {P Q : TopPair.{u}} (f : P ⟶ Q) :
    relCochains n Q →+ relCochains n P where
  toFun φ := ⟨fun σ => φ.1 (push n (Hom.fst f) σ), fun σ => by
    change φ.1 (push n (Hom.fst f) (push n P.map σ)) = 0
    rw [← push_comp, ← Hom.w f, push_comp]
    exact φ.2 _⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The functor `(X, Y) ↦ Cⁿ(X, Y; ℤ)` on pairs. -/
def relCochainFunctor (n : ℕ) : TopPair.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj P := AddCommGrpCat.of (relCochains n P.unop)
  map f := AddCommGrpCat.ofHom (relCochainsMap n f.unop)
  map_id P := by
    ext φ σ
    exact congrArg (fun x => (φ.1 x).down) (push_id n _ σ)
  map_comp f g := by
    ext φ σ
    exact congrArg (fun x => (φ.1 x).down) (push_comp n _ _ σ)

/-- The constant singular `0`-cochain `1` on a space, relative to `∅`. -/
def unitCochain (X : TopCat.{u}) : (relCochainFunctor 0).obj (op (incl.obj X)) :=
  ⟨fun _ => ⟨1⟩, fun σ => PEmpty.elim (TopCat.toSSetObjEquiv _ _ σ (stdSimplex.vertex 0))⟩

/-- The point as a singular `0`-simplex. -/
def pointSimplex : Simplices 0 (TopCat.of PUnit.{u + 1}) :=
  (TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ PUnit.unit)

/-- `C⁰(∗, ∅; ℤ) ≠ 0`: the cochain level of `HZ` is non-degenerate on the point. -/
theorem unitCochain_point_ne_zero : unitCochain (TopCat.of PUnit.{u + 1}) ≠ 0 := by
  intro h
  have := congrArg (fun φ : (relCochainFunctor 0).obj (op (incl.obj (TopCat.of PUnit))) =>
    (φ.1 pointSimplex).down) h
  simp [unitCochain] at this
  exact one_ne_zero (this.trans rfl)

section KU

universe v₁ u₁

/-- The subgroup `ℤ` or `0` of `ℤ` sitting at `E₂^{p,q}`: all of `ℤ` iff `p = 0` and `q` is even
(`H^p(∗; KU^q(∗))`). -/
def kuSub (p q : ℤ) : AddSubgroup (ULift.{v₁} ℤ) := if p = 0 ∧ Even q then ⊤ else ⊥

lemma mem_kuSub {p q : ℤ} (a : ULift.{v₁} ℤ) : a ∈ kuSub p q ↔ (p = 0 ∧ Even q) ∨ a = 0 := by
  unfold kuSub
  split_ifs with h <;> simp [h]

lemma subsingleton_kuSub {p q : ℤ} (h : ¬ (p = 0 ∧ Even q)) :
    Subsingleton (kuSub.{v₁} p q) :=
  ⟨fun a b => Subtype.ext (by
    have ha := (mem_kuSub a.1).1 a.2
    have hb := (mem_kuSub b.1).1 b.2
    simp only [h, false_or] at ha hb
    rw [ha, hb])⟩

/-- Transport between the subgroups `kuSub` at two spots with the same condition (and possibly in
different universes). -/
def kuSubEquiv {p q p' q' : ℤ} (h : (p = 0 ∧ Even q) ↔ (p' = 0 ∧ Even q')) :
    kuSub.{v₁} p q ≃+ kuSub.{u₁} p' q' where
  toFun x := ⟨⟨x.1.down⟩, by
    rcases (mem_kuSub x.1).1 x.2 with hx | hx
    · exact (mem_kuSub _).2 (Or.inl (h.1 hx))
    · exact (mem_kuSub _).2 (Or.inr (by rw [hx]; rfl))⟩
  invFun x := ⟨⟨x.1.down⟩, by
    rcases (mem_kuSub x.1).1 x.2 with hx | hx
    · exact (mem_kuSub _).2 (Or.inl (h.2 hx))
    · exact (mem_kuSub _).2 (Or.inr (by rw [hx]; rfl))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The `E₂`-term `E₂^{p,q} = H^p(∗; KU^q(∗))`: `ℤ` for `p = 0`, `q` even, else `0`. -/
def kuE₂ (p q : ℤ) : AddCommGrpCat.{v₁} := AddCommGrpCat.of (kuSub p q)

/-- The abutment `π_n KU = KU^{-n}(∗)`: `ℤ` for `n` even, `0` for `n` odd. -/
def kuHomotopy (n : ℤ) : AddCommGrpCat.{u₁} := AddCommGrpCat.of (kuSub 0 (-n))

/-- The `r`-th page: the `E₂`-term with zero differentials. -/
def kuPage (r : ℤ) :
    HomologicalComplex AddCommGrpCat.{v₁} (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) where
  X pq := kuE₂ pq.1 pq.2
  d _ _ := 0

/-- The Atiyah–Hirzebruch spectral sequence of `KU` at a point, as Mathlib's `E₂` cohomological
spectral sequence: every page is the `E₂`-term, with zero differentials. -/
def kuSpectralSequence : E₂CohomologicalSpectralSequence AddCommGrpCat.{v₁} where
  page r _ := kuPage r
  iso r _ pq _ _ := (ShortComplex.LeftHomologyData.ofZeros ((kuPage r).sc pq) rfl rfl).homologyIso

/-- The filtration of `π_n KU`: `F⁰ = π_n KU`, `F^s = 0` for `s ≥ 1`. -/
def kuFiltration (n : ℤ) (s : ℕ) : AddSubgroup (kuHomotopy.{u₁} n) := if s = 0 then ⊤ else ⊥

lemma kuFiltration_succ (n : ℤ) (s : ℕ) : kuFiltration.{u₁} n (s + 1) = ⊥ := by
  simp [kuFiltration]

/-- `E_∞^{s, -n-s} ≅ F^s π_n KU / F^{s+1} π_n KU`. -/
def kuEInftyIso (n : ℤ) : (s : ℕ) →
    (kuFiltration.{u₁} n s ⧸ (kuFiltration n (s + 1)).addSubgroupOf (kuFiltration n s)) ≃+
      kuSub.{v₁} (s : ℤ) (-n - s)
  | 0 =>
    (QuotientAddGroup.quotientAddEquivOfEq (by rw [kuFiltration_succ]; simp)).trans <|
      QuotientAddGroup.quotientBot.trans <|
      (AddEquiv.addSubgroupCongr (by simp [kuFiltration])).trans <|
      AddSubgroup.topEquiv.trans (kuSubEquiv (by simp))
  | s + 1 =>
    haveI : Subsingleton (kuFiltration.{u₁} n (s + 1)) := by
      rw [kuFiltration_succ]; infer_instance
    haveI : Subsingleton (kuSub.{v₁} ((s + 1 : ℕ) : ℤ) (-n - (s + 1 : ℕ))) :=
      subsingleton_kuSub (by omega)
    { toFun _ := 0
      invFun _ := 0
      left_inv x := by
        induction x using QuotientAddGroup.induction_on with | H x =>
        obtain rfl := Subsingleton.elim x 0
        rfl
      right_inv _ := Subsingleton.elim _ _
      map_add' _ _ := Subsingleton.elim _ _ }

/-- The Atiyah–Hirzebruch spectral sequence `H^p(∗; KU^q(∗)) ⟹ π_{-(p+q)} KU`, collapsing at
`E₂`, as a strongly convergent spectral sequence (Atiyah–Hirzebruch, *Vector bundles and
homogeneous spaces*, 1961, §2). -/
def kuConvergentSpectralSequence :
    ConvergentSpectralSequence.{v₁, u₁} kuE₂ kuHomotopy where
  E := kuSpectralSequence
  e₂Iso _ _ := Iso.refl _
  isZero p q hp := by
    have := subsingleton_kuSub.{v₁} (p := p) (q := q) (by omega)
    exact AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (kuSub p q))
  F := kuFiltration
  F_zero _ := by simp [kuFiltration]
  F_succ_le n s := by rw [kuFiltration_succ]; exact bot_le
  iInf_F n := eq_bot_iff.2 (iInf_le_of_le 1 (kuFiltration_succ n 0).le)
  complete n x hx := by
    refine ⟨x 1, fun s => ?_⟩
    rcases s with _ | s
    · simp [kuFiltration]
    · rw [kuFiltration_succ, AddSubgroup.mem_bot, sub_eq_zero]
      induction s with
      | zero => rfl
      | succ s ih =>
        have := hx (s + 1)
        rw [kuFiltration_succ, AddSubgroup.mem_bot, sub_eq_zero] at this
        rw [ih, this]
  r₀ _ _ := 2
  two_le_r₀ _ _ := le_rfl
  d_from_eq_zero _ _ _ _ _ := rfl
  d_to_eq_zero _ _ _ _ _ := rfl
  eInftyIso n s := kuEInftyIso n s

/-- The model is not degenerate: its abutment `π₂ KU = ℤ` is non-zero. -/
theorem kuHomotopy_two_nontrivial : ¬ Subsingleton (kuHomotopy.{u₁} 2) := by
  intro h
  have := congrArg (fun x : kuSub.{u₁} 0 (-2) => x.1.down)
    (h.elim ⟨⟨1⟩, (mem_kuSub _).2 (Or.inl ⟨rfl, by decide⟩)⟩ 0)
  exact one_ne_zero this

end KU

end HT.Witnesses.AlgebraicTopology.EllipticCohomology.TMF.Descent
