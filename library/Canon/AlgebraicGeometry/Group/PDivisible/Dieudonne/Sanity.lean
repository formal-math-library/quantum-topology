import Canon.AlgebraicGeometry.Group.PDivisible.Dieudonne
import Mathlib.NumberTheory.Padics.RingHoms

universe u v w

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace PDivisibleGroup.DieudonneExample

variable (p : ℕ) [Fact p.Prime]

/-- `ℤ/pⁿ` as a `ℤ_p`-algebra by reduction mod `pⁿ`. -/
instance zmodPowAlgebra (n : ℕ) : Algebra ℤ_[p] (ZMod (p ^ n)) :=
  (PadicInt.toZModPow n).toAlgebra

/-- For every `n`, `ℤ/pⁿ` is an object of `Nilp` (`n = 0`: the zero ring). -/
theorem exists_nilp_zmod_pow (n : ℕ) :
    ∃ X : CommAlgCat.Nilp p, X.obj = CommAlgCat.of ℤ_[p] (ZMod (p ^ n)) :=
  ⟨⟨CommAlgCat.of ℤ_[p] (ZMod (p ^ n)), ⟨n, by
    show ((p : ZMod (p ^ n))) ^ n = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]⟩⟩, rfl⟩

/-- `ℤ_p` itself is not an object of `Nilp`: `p` is not nilpotent in `ℤ_p`. -/
theorem not_exists_nilp_padicInt :
    ¬ ∃ X : CommAlgCat.Nilp p, X.obj = CommAlgCat.of ℤ_[p] ℤ_[p] := by
  rintro ⟨⟨X, hX⟩, rfl : X = _⟩
  have h : IsNilpotent (p : ℤ_[p]) := hX
  exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h.eq_zero

omit [Fact p.Prime] in
/-- Over `ℤ`, `p` is nilpotent in `ℤ/p²` although `p ≠ 0` there: the condition is nilpotence,
not characteristic `p`. -/
theorem pNilpotent_zmod_sq : CommAlgCat.pNilpotent ℤ p (CommAlgCat.of ℤ (ZMod (p ^ 2))) :=
  ⟨2, by
    show ((p : ZMod (p ^ 2))) ^ 2 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]⟩

/-- `p` is not nilpotent in `ℤ`, so `ℤ` is not an object of `Nilp_ℤ`. -/
theorem not_pNilpotent_int : ¬ CommAlgCat.pNilpotent ℤ p (CommAlgCat.of ℤ ℤ) := fun h => by
  have h' : IsNilpotent (p : ℤ) := h
  exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h'.eq_zero

/-- In `Nilp_ℤ^op` arrows are reversed algebra maps: the reduction `ℤ/p² → ℤ/p` is an arrow from
`ℤ/p` to `ℤ/p²` (the closed immersion `Spec ℤ/p → Spec ℤ/p²`). -/
theorem nonempty_pNilpOp_hom :
    Nonempty ((Opposite.op ⟨CommAlgCat.of ℤ (ZMod p), ⟨1, by
        show (p : ZMod p) ^ 1 = 0
        simp only [pow_one, ZMod.natCast_self]⟩⟩ : CommAlgCat.PNilpOp ℤ p) ⟶
      Opposite.op ⟨CommAlgCat.of ℤ (ZMod (p ^ 2)), pNilpotent_zmod_sq p⟩) :=
  ⟨(ObjectProperty.homMk (CommAlgCat.ofHom
    (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)).toIntAlgHom)).op⟩

omit [Fact p.Prime] in
/-- A faithfully flat map `S → T` in `Nilp_R` generates a covering sieve of `S` for the fpqc
topology on `Nilp_R^op`. -/
theorem generate_singleton_mem_fpqcTopologyPNilpOp {R : Type u} [CommRing R]
    {S T : CommAlgCat.PNilp R p} (φ : S ⟶ T) (hφ : φ.hom.hom.toRingHom.FaithfullyFlat) :
    Sieve.generate (Presieve.singleton φ.op) ∈
      CommAlgCat.fpqcTopologyPNilpOp R p (Opposite.op S) := by
  apply Functor.mem_restrictedTopology_of_functorPushforward_mem
  have h := (flat_and_surjective_SpecMap_iff
    ((forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).map φ.hom)).2 hφ
  have : Flat (Spec.map ((forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).map φ.hom)) := h.1
  have : Surjective (Spec.map ((forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).map φ.hom)) := h.2
  refine Scheme.fpqcTopology.superset_covering ?_
    (Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fpqcPrecoverage
      (Spec.map ((forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).map φ.hom))))
  rintro _ _ ⟨_, g, _, ⟨⟩, rfl⟩
  exact ⟨_, φ.op, g, ⟨_, 𝟙 _, φ.op, Presieve.singleton_self _, Category.id_comp _⟩, rfl⟩

/-- fpqc-covering sieves of schemes are jointly surjective. -/
theorem fpqcTopology_le_jointlySurjectiveTopology :
    Scheme.fpqcTopology.{u} ≤ Scheme.jointlySurjectiveTopology := by
  rw [Scheme.jointlySurjectiveTopology_eq_toGrothendieck_jointlySurjectivePretopology,
    Scheme.jointlySurjectivePretopology,
    Precoverage.toGrothendieck_toPretopology_eq_toGrothendieck]
  exact Precoverage.toGrothendieck_mono fun _ _ hR => hR.2.1

omit [Fact p.Prime] in
/-- The topology on `Nilp_R^op` in which a sieve covers `X` when every arrow into `X` from a
nonzero algebra is refined, through a nonzero algebra, into the sieve. -/
def denseNontrivialTopology (R : Type u) [CommRing R] :
    GrothendieckTopology (CommAlgCat.PNilpOp R p) where
  sieves X := {T | ∀ ⦃Y⦄ (f : Y ⟶ X), Nontrivial Y.unop.obj →
    ∃ (W : CommAlgCat.PNilpOp R p) (g : W ⟶ Y), Nontrivial W.unop.obj ∧ T (g ≫ f)}
  top_mem' _ _ _ hY := ⟨_, 𝟙 _, hY, trivial⟩
  pullback_stable' _ _ _ h hT _ f hY := by
    obtain ⟨W, g, hW, hg⟩ := hT (f ≫ h) hY
    exact ⟨W, g, hW, by simpa only [Sieve.pullback_apply, Category.assoc] using hg⟩
  transitive' _ _ hT T' hT' _ f hY := by
    obtain ⟨W, g, hW, hg⟩ := hT f hY
    obtain ⟨V, k, hV, hk⟩ := hT' hg (𝟙 W) hW
    exact ⟨V, k ≫ g, hV, by
      simpa only [Sieve.pullback_apply, Category.comp_id, Category.assoc] using hk⟩

omit [Fact p.Prime] in
/-- The fpqc topology on `Nilp_R^op` lies below `denseNontrivialTopology`: an fpqc cover of a
nonzero algebra meets every nonzero algebra over it in a nonzero algebra. -/
theorem fpqcTopologyPNilpOp_le_denseNontrivialTopology (R : Type u) [CommRing R] :
    CommAlgCat.fpqcTopologyPNilpOp R p ≤ denseNontrivialTopology p R := by
  rw [CommAlgCat.fpqcTopologyPNilpOp, Functor.restrictedTopology,
    Precoverage.toGrothendieck_le_iff_le_toPrecoverage]
  intro X P hP Y' f hY
  have hJS : ((Sieve.generate (P.map (CommAlgCat.specPNilpOp R p))).pullback
      ((CommAlgCat.specPNilpOp R p).map f)).arrows ∈
      Scheme.jointlySurjectivePrecoverage ((CommAlgCat.specPNilpOp R p).obj Y') :=
    fpqcTopology_le_jointlySurjectiveTopology _ (Scheme.fpqcTopology.pullback_stable _ hP)
  obtain ⟨y⟩ : Nonempty (PrimeSpectrum Y'.unop.obj) := inferInstance
  obtain ⟨_, _, hmap, ⟨z, hz⟩⟩ := hJS y
  obtain ⟨Z, k, hk⟩ := hmap
  rename_i Z₀ u
  obtain ⟨_, ⟨hr⟩, hkr⟩ := hk
  rename_i V r
  let 𝒰 := Z₀.affineOpenCover
  obtain ⟨w, hw⟩ := 𝒰.covers z
  have hA : Nontrivial (𝒰.X (𝒰.idx z)) := w.nontrivial
  let ya := Spec.preimage (𝒰.f (𝒰.idx z) ≫ u)
  let va := Spec.preimage (𝒰.f (𝒰.idx z) ≫ k)
  have hyv : (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).map f.unop.hom ≫ ya =
      (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}).map r.unop.hom ≫ va := by
    apply Spec.map_injective
    simp only [Spec.map_comp, ya, va, Spec.map_preimage]
    exact congrArg (𝒰.f (𝒰.idx z) ≫ ·) hkr.symm
  let A := 𝒰.X (𝒰.idx z)
  let _ : Algebra R A := (ya.hom.comp (algebraMap R Y'.unop.obj)).toAlgebra
  let yAlg : Y'.unop.obj →ₐ[R] A := { ya.hom with commutes' := fun _ => rfl }
  let vAlg : V.unop.obj →ₐ[R] A :=
    { va.hom with
      commutes' := fun c => by
        have := congrArg (fun φ => φ.hom (algebraMap R X.unop.obj c)) hyv
        change ya (f.unop.hom.hom (algebraMap R X.unop.obj c)) =
          va (r.unop.hom.hom (algebraMap R X.unop.obj c)) at this
        change va (algebraMap R V.unop.obj c) = ya (algebraMap R Y'.unop.obj c)
        rw [← r.unop.hom.hom.commutes c, ← f.unop.hom.hom.commutes c]
        exact this.symm }
  have hnil : CommAlgCat.pNilpotent R p (CommAlgCat.of R A) := by
    have h := Y'.unop.property.map yAlg
    rwa [map_natCast] at h
  refine ⟨.op ⟨CommAlgCat.of R A, hnil⟩, (ObjectProperty.homMk (CommAlgCat.ofHom yAlg)).op,
    hA, V, (ObjectProperty.homMk (CommAlgCat.ofHom vAlg)).op, r, hr, ?_⟩
  apply Quiver.Hom.unop_inj
  ext x
  exact congrArg (fun φ => φ.hom x) hyv.symm

omit [Fact p.Prime] in
/-- For a nonzero algebra `S` in `Nilp_R`, the empty sieve on `S` is not fpqc-covering
(`Spec S` is not empty). -/
theorem bot_notMem_fpqcTopologyPNilpOp {R : Type u} [CommRing R] (S : CommAlgCat.PNilp R p)
    [Nontrivial S.obj] : (⊥ : Sieve (Opposite.op S)) ∉ CommAlgCat.fpqcTopologyPNilpOp R p (.op S) :=
  fun h => by
    obtain ⟨_, _, _, h⟩ := fpqcTopologyPNilpOp_le_denseNontrivialTopology p R _ h (𝟙 _) ‹_›
    exact h

omit [Fact p.Prime] in
/-- `T_p A` is the kernel of `Ã → A`, `x ↦ x₀`: a sequence lies in the Tate module iff it
lies in the universal cover and starts at `0`. -/
theorem mem_tateModule_iff (A : Type v) [AddCommGroup A] (x : ℕ → A) :
    x ∈ AddCommGroup.tateModule A (p : ℤ) ↔ x ∈ AddCommGroup.universalCover p A ∧ x 0 = 0 := by
  simp only [AddCommGroup.mem_tateModule, AddCommGroup.mem_universalCover, natCast_zsmul]
  refine ⟨fun h => ⟨h.2, by simpa using h.1 0⟩, fun ⟨h, h0⟩ => ⟨fun n => ?_, h⟩⟩
  have key : ∀ m, p ^ m • x m = x 0 := by
    intro m
    induction m with
    | zero => simp only [pow_zero, one_smul]
    | succ m ih => rw [pow_succ, mul_smul, h m, ih]
  rw [← Nat.cast_pow, natCast_zsmul, key, h0]

/-- The Tate module of the torsion-free group `ℚ` is zero. -/
theorem tateModule_rat : AddCommGroup.tateModule ℚ (p : ℤ) = ⊥ := by
  ext x
  simp only [AddCommGroup.mem_tateModule, AddSubgroup.mem_bot]
  refine ⟨fun h => funext fun n => ?_, fun h => by
    simp only [h, Pi.zero_apply, smul_zero, implies_true, and_self]⟩
  have h1 := h.1 n
  rw [zsmul_eq_mul] at h1
  exact (mul_eq_zero.mp h1).resolve_left
    (by exact_mod_cast pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

/-- The Tate module of `ℚ/ℤ` is not zero: it contains `(p⁻ⁿ mod ℤ)ₙ`. -/
theorem tateModule_ratModInt_ne_bot :
    AddCommGroup.tateModule (ℚ ⧸ (Int.castAddHom ℚ).range) (p : ℤ) ≠ ⊥ := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  intro h
  have hx : (fun n : ℕ => ((((p : ℚ) ^ n)⁻¹ : ℚ) : ℚ ⧸ (Int.castAddHom ℚ).range)) ∈
      AddCommGroup.tateModule (ℚ ⧸ (Int.castAddHom ℚ).range) (p : ℤ) := by
    refine ⟨fun n => ?_, fun n => ?_⟩
    · have h1 : ((p : ℤ) ^ n) • ((p : ℚ) ^ n)⁻¹ = ((1 : ℤ) : ℚ) := by
        rw [zsmul_eq_mul, Int.cast_pow, Int.cast_natCast, Int.cast_one,
          mul_inv_cancel₀ (pow_ne_zero _ hp)]
      rw [← QuotientAddGroup.mk_zsmul, h1, QuotientAddGroup.eq_zero_iff]
      exact ⟨1, rfl⟩
    · have h1 : (p : ℤ) • ((p : ℚ) ^ (n + 1))⁻¹ = ((p : ℚ) ^ n)⁻¹ := by
        rw [zsmul_eq_mul, Int.cast_natCast, pow_succ', mul_inv, ← mul_assoc,
          mul_inv_cancel₀ hp, one_mul]
      rw [← QuotientAddGroup.mk_zsmul, h1]
  rw [h, AddSubgroup.mem_bot] at hx
  obtain ⟨m, hm⟩ := (QuotientAddGroup.eq_zero_iff _).mp (congrFun hx 1)
  replace hm : (m : ℚ) = (p : ℚ)⁻¹ := by rw [← pow_one (p : ℚ)]; exact hm
  have h2 : (2 : ℚ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h0 : (0 : ℚ) < m := hm.symm ▸ inv_pos.mpr (by linarith)
  have h1 : (m : ℚ) < 1 := hm.symm ▸ inv_lt_one_of_one_lt₀ (by linarith)
  have h0' : (0 : ℤ) < m := by exact_mod_cast h0
  have h1' : m < (1 : ℤ) := by exact_mod_cast h1
  omega

/-- The universal cover of `ℚ` is not zero: it contains `(p⁻ⁿ)ₙ`. -/
theorem universalCover_rat_ne_bot : AddCommGroup.universalCover p ℚ ≠ ⊥ := by
  intro h
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hx : (fun n : ℕ => ((p : ℚ) ^ n)⁻¹) ∈ AddCommGroup.universalCover p ℚ := fun n => by
    dsimp only
    rw [nsmul_eq_mul, pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]
  rw [h, AddSubgroup.mem_bot] at hx
  simpa using congrFun hx 0

omit [Fact p.Prime] in
/-- `p` acts bijectively on the universal cover of any abelian group: `Ã` is a `ℤ[1/p]`-module
(for a `p`-divisible group, `G̃` is a sheaf of `ℚ_p`-vector spaces). -/
theorem universalCover_nsmul_bijective (A : Type v) [AddCommGroup A] :
    Function.Bijective fun x : AddCommGroup.universalCover p A => p • x := by
  constructor
  · intro x y hxy
    ext n
    have h : p • (x : ℕ → A) (n + 1) = p • (y : ℕ → A) (n + 1) :=
      congrArg (fun z : AddCommGroup.universalCover p A => (z : ℕ → A) (n + 1)) hxy
    rw [← x.2 n, ← y.2 n]
    exact h
  · intro y
    refine ⟨⟨fun n => (y : ℕ → A) (n + 1), fun n => y.2 (n + 1)⟩, ?_⟩
    ext n
    exact y.2 n

/-- The Tate-module presheaf of the constant presheaf `ℚ` vanishes at every object. -/
theorem tateModule_const_rat_subsingleton {C : Type u} [Category.{w} C] (S : C) :
    Subsingleton ((((Functor.const C).obj (AddCommGrpCat.of ℚ)).tateModule p).obj S) := by
  change Subsingleton (AddCommGroup.tateModule ℚ (p : ℤ))
  refine ⟨fun x y => Subtype.ext ?_⟩
  rw [AddSubgroup.mem_bot.mp ((tateModule_rat p).le x.2),
    AddSubgroup.mem_bot.mp ((tateModule_rat p).le y.2)]

/-- The Tate-module presheaf of the constant presheaf `ℚ/ℤ` is nonzero at every object. -/
theorem tateModule_const_ratModInt_nontrivial {C : Type u} [Category.{w} C] (S : C) :
    Nontrivial ((((Functor.const C).obj
      (AddCommGrpCat.of (ℚ ⧸ (Int.castAddHom ℚ).range))).tateModule p).obj S) :=
  (AddSubgroup.nontrivial_iff_ne_bot _).mpr (tateModule_ratModInt_ne_bot p)

/-- The universal-cover presheaf of the constant presheaf `ℚ` is nonzero at every object. -/
theorem universalCover_const_rat_nontrivial {C : Type u} [Category.{w} C] (S : C) :
    Nontrivial ((((Functor.const C).obj (AddCommGrpCat.of ℚ)).universalCover p).obj S) :=
  (AddSubgroup.nontrivial_iff_ne_bot _).mpr (universalCover_rat_ne_bot p)

omit [Fact p.Prime] in
/-- In the universal cover, `pᵐ x_{n+m} = x_n`. -/
theorem pow_nsmul_universalCover_apply {A : Type v} [AddCommGroup A] {x : ℕ → A}
    (hx : x ∈ AddCommGroup.universalCover p A) (n m : ℕ) : p ^ m • x (n + m) = x n := by
  induction m with
  | zero => rw [pow_zero, one_smul, add_zero]
  | succ m ih => rw [pow_succ, mul_smul, ← add_assoc, hx, ih]

omit [Fact p.Prime] in
/-- The universal-cover presheaf of a presheaf of groups killed by `pᵏ` vanishes. -/
theorem universalCover_obj_subsingleton_of_pow_nsmul_eq_zero {C : Type u} [Category.{w} C]
    (F : C ⥤ AddCommGrpCat.{v}) (k : ℕ) (hF : ∀ (S : C) (x : F.obj S), p ^ k • x = 0) (S : C) :
    Subsingleton ((F.universalCover p).obj S) := by
  refine ⟨fun x y => Subtype.ext (funext fun n => ?_)⟩
  rw [← pow_nsmul_universalCover_apply p x.2 n k, ← pow_nsmul_universalCover_apply p y.2 n k,
    hF, hF]

omit [Fact p.Prime] in
/-- The Tate-module presheaf of a presheaf of groups killed by `pᵏ` vanishes. -/
theorem tateModule_obj_subsingleton_of_pow_nsmul_eq_zero {C : Type u} [Category.{w} C]
    (F : C ⥤ AddCommGrpCat.{v}) (k : ℕ) (hF : ∀ (S : C) (x : F.obj S), p ^ k • x = 0) (S : C) :
    Subsingleton ((F.tateModule p).obj S) := by
  refine ⟨fun x y => Subtype.ext (funext fun n => ?_)⟩
  have hx := ((mem_tateModule_iff p _ _).mp x.2).1
  have hy := ((mem_tateModule_iff p _ _).mp y.2).1
  rw [← pow_nsmul_universalCover_apply p hx n k, ← pow_nsmul_universalCover_apply p hy n k,
    hF, hF]

omit [Fact p.Prime] in
/-- `p` acts bijectively on every value of the universal-cover presheaf. -/
theorem universalCover_obj_nsmul_bijective {C : Type u} [Category.{w} C]
    (F : C ⥤ AddCommGrpCat.{v}) (S : C) :
    Function.Bijective fun x : (F.universalCover p).obj S => p • x :=
  universalCover_nsmul_bijective p (F.obj S)

end PDivisibleGroup.DieudonneExample
