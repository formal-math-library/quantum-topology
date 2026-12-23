import Canon.AlgebraicTopology.EllipticCohomology.TMF.Degree
import Mathlib.Algebra.Category.Grp.FilteredColimits

noncomputable section

universe u

open CategoryTheory Limits Opposite TopPair OnePoint unitInterval

namespace TopPair

/-- The boundary of `I⁰` is empty: `(I⁰, ∂I⁰) = (∗, ∅)`.
Catalogue: ht-con-tmf-degree. -/
theorem ofCube_zero_isEmpty : IsEmpty (ofCube.{u} 0).left :=
  ⟨fun x => x.2.elim fun i _ => i.elim0⟩

/-- For `d ≥ 1` the boundary of `Iᵈ` is nonempty: the corner `0` lies on it.
Catalogue: ht-con-tmf-degree. -/
theorem ofCube_succ_zero_mem (d : ℕ) :
    (⟨0⟩ : ULift.{u} (Fin (d + 1) → I)) ∈ Set.range (ofCube.{u} (d + 1)).map :=
  ⟨⟨⟨0⟩, 0, Or.inl rfl⟩, rfl⟩

/-- The top face `x ↦ (x, 1)` puts `1` in the last coordinate. Fails if the face is the bottom face
`x ↦ (x, 0)`.
Catalogue: ht-con-tmf-degree. -/
theorem topFace_last (d : ℕ) (x : (ofCube.{u} d).left) :
    ((topFace.{u} d).left x).val.val.down (Fin.last d) = 1 :=
  Fin.snoc_last (α := fun _ => I) _ _

/-- The top face keeps the first `d` coordinates: `(x, 1)` restricted to `Fin d` is `x`.
Catalogue: ht-con-tmf-degree. -/
theorem topFace_castSucc (d : ℕ) (x : (ofCube.{u} d).right) (i : Fin d) :
    ((topFace.{u} d).right x).val.down i.castSucc = x.down i :=
  Fin.snoc_castSucc (α := fun _ => I) _ _ _

/-- The open top face is the complement of `Λ`: for `x` in the open cube, `(x, 1) ∉ Λ`. Fails if
the face is the bottom face, which lies in `Λ`.
Catalogue: ht-con-tmf-degree. -/
theorem topFace_not_mem (d : ℕ) (x : (ofCube.{u} d).right)
    (hx : ∀ i, (x.down i : ℝ) ∈ Set.Ioo 0 1) :
    (topFace.{u} d).right x ∉ Set.range (boundaryPair.{u} d).map := by
  rintro ⟨⟨y, i, hi⟩, hy⟩
  change y = _ at hy
  subst hy
  induction i using Fin.lastCases with
  | last =>
    rcases hi with h | ⟨_, h⟩
    · change Fin.snoc (α := fun _ => I) x.down 1 (Fin.last d) = 0 at h
      rw [Fin.snoc_last] at h
      exact one_ne_zero h
    · exact h rfl
  | cast i =>
    change Fin.snoc (α := fun _ => I) x.down 1 i.castSucc = 0 ∨
      (Fin.snoc (α := fun _ => I) x.down 1 i.castSucc = 1 ∧ _) at hi
    rw [Fin.snoc_castSucc] at hi
    rcases hi with h | ⟨h, _⟩
    · exact (hx i).1.ne' (congrArg Subtype.val h)
    · exact (hx i).2.ne (congrArg Subtype.val h)

/-- Degenerate case `d = 0`: `∂I¹ = {0, 1}` and `Λ = {0}`, so the point `1` is not in `Λ`.
Catalogue: ht-con-tmf-degree. -/
theorem boundaryPair_zero_mem_iff (y : (ofCube.{u} 1).left) :
    y ∈ Set.range (boundaryPair.{u} 0).map ↔ y.val.down 0 = 0 := by
  constructor
  · rintro ⟨⟨z, i, hi⟩, rfl⟩
    rcases hi with h | ⟨_, h⟩
    · obtain rfl : i = 0 := Fin.eq_zero i
      exact h
    · exact absurd (Fin.eq_zero i) h
  · exact fun h => ⟨⟨y, 0, Or.inl h⟩, rfl⟩

/-- Every boundary point with a coordinate `0` lies in `Λ`; in particular the bottom face does.
Catalogue: ht-con-tmf-degree. -/
theorem boundaryPair_mem_of_eq_zero (d : ℕ) (y : (ofCube.{u} (d + 1)).left) (i : Fin (d + 1))
    (h : y.val.down i = 0) : y ∈ Set.range (boundaryPair.{u} d).map :=
  ⟨⟨y, i, Or.inl h⟩, rfl⟩

/-- The subspace of `(Sᵐ, ∞)` is the basepoint `∞`.
Catalogue: ht-con-tmf-degree. -/
theorem ofSphere_snd_eq (m : ℕ) (y : (ofSphere.{u} m).left) : y.val = ⟨∞⟩ := y.2

/-- No finite point of `Sᵐ = OnePoint ℝᵐ` lies in the subspace of `(Sᵐ, ∞)`.
Catalogue: ht-con-tmf-degree. -/
theorem ofSphere_coe_not_mem (m : ℕ) (x : Fin m → ℝ) :
    (⟨(x : sphere m)⟩ : ULift.{u} (sphere m)) ∉ Set.range (ofSphere.{u} m).map := by
  rintro ⟨⟨y, hy⟩, h⟩
  change y = _ at h
  subst h
  exact OnePoint.coe_ne_infty x (congrArg ULift.down hy)

/-- The map of pairs of `q` is `q` on `Iᵈ`.
Catalogue: ht-con-tmf-degree. -/
theorem ofGenLoop_fst {d m : ℕ} (q : GenLoop (Fin d) (sphere m) ∞) (x : (ofCube.{u} d).right) :
    ((ofGenLoop.{u} q).right x).down = q x.down := rfl

/-- Distinct maps `q` give distinct maps of pairs.
Catalogue: ht-con-tmf-degree. -/
theorem ofGenLoop_injective {d m : ℕ} {q q' : GenLoop (Fin d) (sphere m) ∞}
    (h : ofGenLoop.{u} q = ofGenLoop.{u} q') : q = q' :=
  Subtype.ext (ContinuousMap.ext fun x =>
    congrArg (fun f : ofCube.{u} d ⟶ ofSphere.{u} m => (f.right ⟨x⟩).down) h)

/-- `(I⁰, ∂I⁰) → (∗, ∅)` is the only map of pairs.
Catalogue: ht-con-tmf-degree. -/
theorem cubeZeroToPoint_unique (f : ofCube.{u} 0 ⟶ incl.obj (TopCat.of PUnit.{u + 1})) :
    f = cubeZeroToPoint := by
  have := ofCube_zero_isEmpty.{u}
  ext x
  · exact isEmptyElim x
  · rfl

/-- `I⁰ → ∗` is a bijection.
Catalogue: ht-con-tmf-degree. -/
theorem cubeZeroToPoint_bijective : Function.Bijective (cubeZeroToPoint.{u}.right) :=
  ⟨fun _ _ _ => ULift.ext _ _ (funext fun i => i.elim0), fun _ => ⟨⟨fun i => i.elim0⟩, rfl⟩⟩

end TopPair

namespace MultiplicativeCohomologyTheory

/-- `E⁰(∗)` is a ring whose unit is the unit `1 ∈ E⁰(∗)` of the theory.
Catalogue: ht-con-tmf-degree. -/
theorem coeff_zero_one (E : MultiplicativeCohomologyTheory.{u}) :
    (1 : E.coeff 0) = E.one (TopCat.of PUnit.{u + 1}) := rfl

variable {E : MultiplicativeCohomologyTheory.{u}}

/-- The unit `1 ∈ πˢ_0`, represented by a coordinatewise increasing collapse `Iᵐ → Sᵐ` at any
level, has degree `1 ∈ E⁰(∗)`: the unit map is unital in `π₀`. Fails if `ι_m` is `-σ_m 1` or
if the degree is pinned only on bottom-level representatives.
Catalogue: ht-con-tmf-degree. -/
theorem UnitDegree.deg_collapse (D : E.UnitDegree) (j : ℕ)
    (c : GenLoop (Fin ((0 : ℤ).toNat + j + 2)) (sphere ((-0 : ℤ).toNat + j + 2)) ∞)
    (φ : Fin ((-0 : ℤ).toNat + j + 2) → ℝ → ℝ)
    (hφ : ∀ i, StrictMonoOn (φ i) (Set.Ioo 0 1) ∧ φ i '' Set.Ioo 0 1 = Set.univ)
    (hc : ∀ t : Fin ((-0 : ℤ).toNat + j + 2) → I, (∀ i, (t i : ℝ) ∈ Set.Ioo 0 1) →
      c t = ((fun i => φ i (t i) : Fin ((-0 : ℤ).toNat + j + 2) → ℝ) : sphere _)) :
    D.deg 0 (colimit.ι (SymmetricSpectrum.stableStemLevels 0) j (Additive.ofMul ⟦c⟧)) =
      E.one (TopCat.of PUnit) := by
  rw [D.deg_class 0 j (by omega) c, AddEquiv.symm_apply_eq]
  exact D.sphereClass_collapse _ (by omega) c φ hφ hc

/-- The laws of `UnitDegree` determine the degree: two structures with the same suspension
isomorphisms and sphere classes have the same degree in every stem. Fails if the degree is pinned
only on representatives at the bottom level `j = 0` of the colimit.
Catalogue: ht-con-tmf-degree. -/
theorem UnitDegree.deg_ext (D D' : E.UnitDegree) (hs : ∀ n k d h, D.susp n k d h = D'.susp n k d h)
    (hι : ∀ m, D.sphereClass m = D'.sphereClass m) (l : ℤ) : D.deg l = D'.deg l := by
  ext x
  obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep (SymmetricSpectrum.stableStemLevels l) x
  obtain ⟨q, rfl⟩ : ∃ q : GenLoop (Fin (l.toNat + j + 2)) (sphere ((-l).toNat + j + 2)) ∞,
      y = Additive.ofMul ⟦q⟧ :=
    ⟨(Additive.toMul y : HomotopyGroup _ _ _).out, (congrArg Additive.ofMul
      (Quotient.out_eq (Additive.toMul y : HomotopyGroup _ _ _))).symm⟩
  have h1 := D.deg_class l j (by omega) q
  have h2 := D'.deg_class l j (by omega) q
  simp only [hs, hι] at h1
  exact h1.trans h2.symm

/-- The zero theory `Aⁿ(X, Y) = 0` (the zero ring), a helper for the degenerate case. -/
def UnitDegree.zeroTheory : MultiplicativeCohomologyTheory.{u} where
  A := fun _ => (Functor.const _).obj (AddCommGrpCat.of PUnit.{u + 1})
  δ := fun _ => { app := fun _ => AddCommGrpCat.ofHom 0, naturality := fun _ _ _ => rfl }
  homotopy := by intros; rfl
  exact_left := fun _ _ _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  exact_mid := fun _ _ _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  exact_right := fun _ _ _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  weakEquiv := fun _ _ _ _ _ => inferInstanceAs (IsIso (𝟙 (AddCommGrpCat.of PUnit.{u + 1})))
  excision := fun _ _ _ _ _ => inferInstanceAs (IsIso (𝟙 (AddCommGrpCat.of PUnit.{u + 1})))
  additive := fun _ _ _ => ⟨fun _ _ _ => rfl, fun _ => ⟨0, rfl⟩⟩
  mul := fun _ _ _ _ _ => 0
  one := fun _ => 0
  one_mul := by intros; rfl
  mul_one := by intros; rfl
  mul_assoc := by intros; rfl
  mul_comm := by intros; rfl
  map_mul := by intros; rfl
  map_one := by intros; rfl

/-- Degenerate case: the zero theory, with the zero suspension isomorphisms, zero sphere classes
and the zero degree, is a `UnitDegree`; the fields are jointly satisfiable. -/
def UnitDegree.zero : (UnitDegree.zeroTheory.{u}).UnitDegree where
  susp := fun _ _ _ _ =>
    { toFun := fun _ => 0, invFun := fun _ => 0, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
  susp_zero := by intros; rfl
  susp_succ := by intros; rfl
  sphereClass := fun _ => 0
  sphereClass_collapse := by intros; rfl
  deg := fun _ => 0
  deg_class := by intros; rfl

end MultiplicativeCohomologyTheory

namespace EInfinityModel

variable {M : EInfinityModel.{u}} {Tmf : M.W.Localization}

/-- For an E∞-ring `X`, the coefficient group `X^{-l}(∗)` is the homotopy group `π_l X`.
Catalogue: ht-con-tmf-degree. -/
theorem coeff_neg_eq_homotopyGroup (X : M.W.Localization) (l : ℤ) :
    (M.forgetLocalized.obj X).coeff (-l) = (M.homotopyGroup l).obj X := rfl

/-- The tmf-degree vanishes in negative stems: `π_l tmf = 0` for `l < 0` since `tmf = τ≥0 Tmf`.
Fails for a degree valued in the non-connective `Tmf`, where `π_{-21} Tmf ≠ 0`.
Catalogue: ht-con-tmf-degree. -/
theorem tmfDegree_of_neg {tmf : M.ConnectiveTMF Tmf} (D : TMFDegree tmf) {l : ℤ} (hl : l < 0)
    (x : SymmetricSpectrum.stableStem l) : tmfDegree D l x = 0 := by
  have h := congrArg (fun f => (AddCommGrpCat.Hom.hom f) (tmfDegree D l x))
    ((tmf.isZero l hl).eq_of_src (𝟙 _) 0)
  simpa using h

/-- The tmf-degree sends the unit of `πˢ_0` (a coordinatewise increasing collapse) to the unit
`1 ∈ π₀ tmf`. Fails if the tmf-degree is the negative of the unit-induced map.
Catalogue: ht-con-tmf-degree. -/
theorem tmfDegree_collapse {tmf : M.ConnectiveTMF Tmf} (D : TMFDegree tmf) (j : ℕ)
    (c : GenLoop (Fin ((0 : ℤ).toNat + j + 2)) (sphere ((-0 : ℤ).toNat + j + 2)) ∞)
    (φ : Fin ((-0 : ℤ).toNat + j + 2) → ℝ → ℝ)
    (hφ : ∀ i, StrictMonoOn (φ i) (Set.Ioo 0 1) ∧ φ i '' Set.Ioo 0 1 = Set.univ)
    (hc : ∀ t : Fin ((-0 : ℤ).toNat + j + 2) → I, (∀ i, (t i : ℝ) ∈ Set.Ioo 0 1) →
      c t = ((fun i => φ i (t i) : Fin ((-0 : ℤ).toNat + j + 2) → ℝ) : sphere _)) :
    tmfDegree D 0 (colimit.ι (SymmetricSpectrum.stableStemLevels 0) j (Additive.ofMul ⟦c⟧)) =
      (M.forgetLocalized.obj tmf.obj).one (TopCat.of PUnit) :=
  D.deg_collapse j c φ hφ hc

end EInfinityModel
