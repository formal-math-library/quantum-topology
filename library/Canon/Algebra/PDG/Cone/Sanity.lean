/-
Tests for cones of morphisms of p-DG modules.
-/
import Canon.Algebra.PDG.Cone
import Canon.Algebra.PDG.Module.Sanity
import Canon.Lemmas.PDG.Derived.ModCategory
import Mathlib.Algebra.CharP.Two

/-!
# Tests for cones

For `p = 2` the cone of `u : M → N` is `N ⊕ M` with `∂ (n, m) = (∂ n + u m, ∂ m)`; for `p = 3` a
component steps to the next before it is glued to `N`.  The cone of an identity is contractible,
that of a zero map is not, and a morphism followed by the embedding into its cone is
null-homotopic.
-/

noncomputable section

open CategoryTheory

namespace PDG

namespace ConeSanity

open ModuleSanity

universe u

/-- `𝔽₃` in degree `0`. -/
def zeroDegree (i : ℤ) : Submodule (ZMod 3) (ZMod 3) :=
  if i = 0 then ⊤ else ⊥

theorem mem_zeroDegree {i : ℤ} {x : ZMod 3} : x ∈ zeroDegree i ↔ (i ≠ 0 → x = 0) := by
  unfold zeroDegree
  split_ifs with h <;> simp [h]

/-- The pieces `zeroDegree` are a grading. -/
theorem isInternal_zeroDegree : DirectSum.IsInternal zeroDegree := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_def.2 fun i => ?_) (eq_top_iff.2 (le_iSup_of_le 0 (by simp [zeroDegree])))
  rcases eq_or_ne i 0 with rfl | hi
  · have : ⨆ j ≠ (0 : ℤ), zeroDegree j = ⊥ := by
      simp only [iSup_eq_bot]
      intro j hj
      simp [zeroDegree, hj]
    rw [this]
    exact disjoint_bot_right
  · simp [zeroDegree, hi]

/-- `𝔽₃` as a p-DG algebra. -/
abbrev baseThree : Alg (ZMod 3) 3 2 where
  carrier := ZMod 3
  grading := zeroDegree
  d := 0
  isPDGAlgebra :=
    { graded :=
        { one_mem := mem_zeroDegree.2 fun h => absurd rfl h
          mul_mem := fun i j a b ha hb => mem_zeroDegree.2 fun h => by
            rcases eq_or_ne i 0 with rfl | hi
            · rw [mem_zeroDegree.1 hb (by simpa using h), mul_zero]
            · rw [mem_zeroDegree.1 ha hi, zero_mul] }
      isInternal := isInternal_zeroDegree
      leibniz := fun a b => by simp
      map_mem := fun i a _ => by simp
      pow_eq_zero := zero_pow three_ne_zero }

/-- `𝔽₃` as a module over itself. -/
abbrev pointThree : Mod baseThree where
  carrier := ZMod 3
  isModule := inferInstanceAs (_root_.Module (ZMod 3) (ZMod 3))
  isScalarTower := inferInstanceAs (IsScalarTower (ZMod 3) (ZMod 3) (ZMod 3))
  grading := zeroDegree
  d := 0
  isInternal := isInternal_zeroDegree
  smul_mem := baseThree.isPDGAlgebra.graded.mul_mem
  map_mem i m _ := by simp
  leibniz a m := by simp
  pow_eq_zero := zero_pow three_ne_zero

/-- Membership in the degree-zero pieces of `𝔽₂`. -/
theorem mem_pieces_top_bot {i : ℤ} {x : K} : x ∈ pieces ⊤ ⊥ i ↔ (i ≠ 0 → x = 0) := by
  unfold pieces
  split_ifs with h <;> simp [h]

/-- The zero endomorphism of the one-dimensional module. -/
def zeroEnd : pointMod ⟶ pointMod :=
  ⟨0, fun _ _ _ => zero_mem _, fun _ => (map_zero _).symm⟩

/-- The differential of a cone is the sum of that of the components and the step. -/
theorem cone_d_apply {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ}
    {A : Alg k p δ} {M N : Mod A} (f : M ⟶ N) (x : N.carrier × (Fin (p - 1) → M.carrier)) :
    (Mod.cone f).d x = (Mod.coneDiag M N x + Mod.coneStep f x : N.carrier × _) :=
  rfl

/-- Value. The differential of a cone for `p = 2`. -/
theorem cone_d_two {k : Type u} [CommRing k] [CharP k 2] {δ : ℤ} {A : Alg k 2 δ} {M N : Mod A}
    (f : M ⟶ N) (n : N.carrier) (m : M.carrier) :
    (Mod.cone f).d (n, fun _ => m) = (N.d n + f.toLinearMap m, fun _ => M.d m) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp [cone_d_apply, Mod.coneDiag, Mod.coneStep]
  · simp [cone_d_apply, Mod.coneDiag, Mod.coneStep]

/-- Value. For `p = 3` the first component goes to the second and the second to `N`. -/
theorem cone_d_three :
    (Mod.cone (𝟙 pointThree)).d ((0 : ZMod 3), ![(1 : ZMod 3), 0]) =
        ((0 : ZMod 3), ![(0 : ZMod 3), 1]) ∧
      (Mod.cone (𝟙 pointThree)).d ((0 : ZMod 3), ![(0 : ZMod 3), 1]) =
        ((1 : ZMod 3), ![(0 : ZMod 3), 0]) := by
  constructor <;>
    refine Prod.ext ?_ (funext fun i => ?_) <;>
    (try fin_cases i) <;>
    simp [cone_d_apply, Mod.coneDiag, Mod.coneStep, Fin.sum_univ_two, Mod.id_toLinearMap]

/-- Value. For `p = 3` and `δ = 2` the components of the cone of `k → k` have degrees `-4` and
`-2`, and `N` keeps degree `0`. -/
theorem cone_degrees :
    ((0 : ZMod 3), ![(1 : ZMod 3), 0]) ∈
        (Mod.cone (𝟙 pointThree)).grading (-4) ∧
      ((0 : ZMod 3), ![(0 : ZMod 3), 1]) ∈
        (Mod.cone (𝟙 pointThree)).grading (-2) ∧
      ((1 : ZMod 3), ![(0 : ZMod 3), 0]) ∈
        (Mod.cone (𝟙 pointThree)).grading 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    refine Submodule.mem_prod.2 ⟨mem_zeroDegree.2 fun h => ?_,
      Submodule.mem_pi.2 fun i _ => mem_zeroDegree.2 fun h => ?_⟩ <;>
    (try fin_cases i) <;> simp_all

section General

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {δ : ℤ} {A : Alg k p δ}
  {M N : Mod A}

/-- Property. `N` embeds in the cone by a morphism of p-DG modules. -/
theorem exists_incl (f : M ⟶ N) :
    ∃ ι : N ⟶ Mod.cone f, ∀ n, ι.toLinearMap n = (n, 0) := by
  refine ⟨⟨{ toFun := fun n => (n, 0)
             map_add' := fun a b => Prod.ext rfl (add_zero (0 : Fin (p - 1) → M.carrier)).symm
             map_smul' := fun c a => Prod.ext rfl
               (smul_zero (A := Fin (p - 1) → M.carrier) c).symm },
    fun e n hn => Submodule.mem_prod.2 ⟨hn, Submodule.mem_pi.2 fun _ _ => zero_mem _⟩,
    fun n => ?_⟩, fun n => rfl⟩
  show (N.d n, (0 : Fin (p - 1) → M.carrier)) = Mod.coneDiag M N (n, 0) + Mod.coneStep f (n, 0)
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp [Mod.coneDiag, Mod.coneStep]
  · simp [Mod.coneDiag, Mod.coneStep]

end General

/-- Property. For `p = 2` a morphism followed by the embedding into its cone is null-homotopic,
over the algebra. -/
theorem comp_incl_isNullHomotopic {k : Type u} [CommRing k] [CharP k 2] {δ : ℤ} {A : Alg k 2 δ}
    {M N : Mod A} (f : M ⟶ N) :
    IsNullHomotopic A.carrier (M := M) (N := Mod.cone f) fun m => (f.toLinearMap m, 0) := by
  refine ⟨{ toFun := fun m => ((0 : N.carrier), fun _ => m)
            map_add' := fun a b => Prod.ext (add_zero (0 : N.carrier)).symm rfl
            map_smul' := fun c a => Prod.ext (smul_zero (A := N.carrier) c).symm rfl },
    fun i m hm => ?_, fun m => ?_⟩
  · refine Submodule.mem_prod.2 ⟨zero_mem _, Submodule.mem_pi.2 fun j _ => ?_⟩
    have hj : ((j : ℕ) : ℤ) = 0 := by omega
    show m ∈ M.grading _
    simpa [hj] using hm
  · have h2 : ∀ x : M.carrier, x + x = 0 := fun x => by
      rw [← two_nsmul, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Module.End.one_apply, Nat.reduceSub, Nat.sub_self]
    show ((f.toLinearMap m, 0) : N.carrier × (Fin (2 - 1) → M.carrier)) =
      ((0 : N.carrier), fun _ => M.d m) +
        (Mod.coneDiag M N ((0 : N.carrier), fun _ => m) +
          Mod.coneStep f ((0 : N.carrier), fun _ => m))
    refine Prod.ext ?_ (funext fun j => ?_)
    · show f.toLinearMap m =
        (0 : N.carrier) + ((Mod.coneDiag M N ((0 : N.carrier), fun _ => m)).1 +
          (Mod.coneStep f ((0 : N.carrier), fun _ => m)).1)
      simp [Mod.coneDiag, Mod.coneStep]
    · show (0 : M.carrier) = M.d m + ((Mod.coneDiag M N ((0 : N.carrier), fun _ => m)).2 j +
          (Mod.coneStep f ((0 : N.carrier), fun _ => m)).2 j)
      simp [Mod.coneDiag, Mod.coneStep, h2]

/-- Give-back. The cone of the identity of the one-dimensional module is the contractible pair,
shifted. -/
theorem cone_id_point_iso : Nonempty (Mod.cone (𝟙 pointMod) ≅ pairMod.shift (-1)) := by
  have hfst : ∀ (e : ℤ) (x : K × (Fin (2 - 1) → K)),
      x ∈ (Mod.cone (𝟙 pointMod)).grading e ↔ (x.2 0, x.1) ∈ (pairMod.shift (-1)).grading e :=
    fun e x => by
    show _ ↔ (x.2 0, x.1) ∈ pairGrading (e - -1)
    rw [mem_pairGrading]
    refine ⟨fun h => ?_, fun ⟨ha, hb⟩ => ?_⟩
    · obtain ⟨h₁, h₂⟩ := Submodule.mem_prod.1 h
      refine ⟨fun h0 => by_contra fun he => h0 ((mem_pieces_top_bot).1
        (Submodule.mem_pi.1 h₂ 0 trivial) (by simpa using he)), fun h0 => by_contra fun he =>
          h0 ((mem_pieces_top_bot).1 h₁ (by omega))⟩
    · refine Submodule.mem_prod.2 ⟨mem_pieces_top_bot.2 fun he => by_contra fun h0 => ?_,
        Submodule.mem_pi.2 fun l _ => mem_pieces_top_bot.2 fun he => by_contra fun h0 => ?_⟩
      · exact he (by have := hb h0; omega)
      · obtain rfl : l = 0 := Fin.ext (by omega)
        exact he (by have := ha h0; simp; omega)
  let fwd : (Mod.cone (𝟙 pointMod)).carrier →ₗ[baseAlg.carrier]
      pairMod.carrier :=
    { toFun := fun x : K × (Fin (2 - 1) → K) => (x.2 0, x.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let bwd : pairMod.carrier →ₗ[baseAlg.carrier]
      (Mod.cone (𝟙 pointMod)).carrier :=
    { toFun := fun y : K × K => (y.2, fun _ => y.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfwd : ∀ x, fwd ((Mod.cone (𝟙 pointMod)).d x) = pairMod.d (fwd x) := fun x => by
    refine Prod.ext ?_ ?_
    · show (Mod.coneDiag pointMod pointMod x).2 0 +
        (Mod.coneStep (𝟙 pointMod) x).2 0 = (0 : K)
      simp [Mod.coneDiag, Mod.coneStep]; rfl
    · show (Mod.coneDiag pointMod pointMod x).1 +
        (Mod.coneStep (𝟙 pointMod) x).1 = x.2 0
      simp [Mod.coneDiag, Mod.coneStep, Mod.id_toLinearMap]; rfl
  have hbwd : ∀ x, bwd (fwd x) = x := fun x =>
    Prod.ext rfl (funext fun i => congrArg x.2 (Fin.ext (by omega)))
  exact ⟨⟨⟨fwd, fun e x => (hfst e x).1, hfwd⟩,
    ⟨bwd, fun e y hy => (hfst e _).2 hy, fun y =>
      (hbwd _).symm.trans ((congrArg bwd (hfwd (bwd y))).trans rfl) |>.symm⟩,
    Mod.hom_ext hbwd, Mod.hom_ext fun y => rfl⟩⟩

/-- Example. The cone of the identity is contractible. -/
theorem cone_id_contractible :
    IsNullHomotopic K (M := Mod.cone (𝟙 pointMod))
      (N := Mod.cone (𝟙 pointMod)) fun x => x := by
  refine ⟨{ toFun := fun x => ((0 : K), fun _ => x.1),
            map_add' := fun a b => Prod.ext (add_zero (0 : K)).symm rfl,
            map_smul' := fun c a => Prod.ext (smul_zero (A := K) c).symm rfl },
    fun i x hx => ?_, fun x => ?_⟩
  · refine Submodule.mem_prod.2 ⟨zero_mem _, Submodule.mem_pi.2 fun j _ =>
      mem_pieces_top_bot.2 fun he => ?_⟩
    exact mem_pieces_top_bot.1 (Submodule.mem_prod.1 hx).1 (by simpa using he)
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      Module.End.one_apply, Nat.reduceSub, Nat.sub_self]
    refine Prod.ext ?_ (funext fun j => ?_)
    · show x.1 = (0 : K) +
        ((Mod.coneDiag pointMod pointMod
            ((0 : K), fun _ => x.1)).1 +
          (Mod.coneStep (𝟙 pointMod) ((0 : K), fun _ => x.1)).1)
      simp [Mod.coneDiag, Mod.coneStep, Mod.id_toLinearMap]
    · show x.2 j = ((Mod.coneDiag pointMod pointMod x).1 +
          (Mod.coneStep (𝟙 pointMod) x).1) +
        ((Mod.coneDiag pointMod pointMod
            ((0 : K), fun _ => x.1)).2 j +
          (Mod.coneStep (𝟙 pointMod) ((0 : K), fun _ => x.1)).2 j)
      obtain rfl : j = 0 := Fin.ext (by omega)
      simp [Mod.coneDiag, Mod.coneStep, Mod.id_toLinearMap]; rfl

/-- Non-example. The cone of a zero endomorphism is not contractible. -/
theorem cone_zero_not_contractible :
    ¬ IsNullHomotopic K
      (M := Mod.cone zeroEnd)
      (N := Mod.cone zeroEnd) fun x => x :=
  fun ⟨h, _, e⟩ => by
  have hd : (Mod.cone zeroEnd).d = 0 :=
    LinearMap.ext fun x => Prod.ext
      (show (Mod.coneDiag pointMod pointMod x).1 +
          (Mod.coneStep zeroEnd x).1 = 0 by
        simp [Mod.coneDiag, Mod.coneStep, zeroEnd]; rfl)
      (funext fun j => show (Mod.coneDiag pointMod pointMod x).2 j +
          (Mod.coneStep zeroEnd x).2 j = 0 by
        simp [Mod.coneDiag, Mod.coneStep, zeroEnd]; rfl)
  have e1 := e ((1 : K), fun _ => (0 : K))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.reduceSub, Nat.sub_self, Module.End.one_apply] at e1
  rw [hd] at e1
  replace e1 := e1.trans (show (h 0 + 0) = 0 by rw [map_zero, add_zero])
  exact one_ne_zero (congrArg Prod.fst e1)

end ConeSanity

end PDG

end
