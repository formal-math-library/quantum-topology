import Canon.AlgebraicGeometry.FlagVariety.LineBundle

universe u

open CategoryTheory

noncomputable section

namespace FlagVariety

variable {G : Type*} [Group G] {B : Subgroup G} {k : Type*} [CommRing k]

/-- Membership in a fibre of `P ×^B k_λ̄`: supported on the orbit, and `f(p·b) = λ̄(b)⁻¹ f(p)`. -/
theorem mem_associatedLineBundle_iff (U : Subgroup B) [U.Normal] (l : B ⧸ U →* kˣ) (P : Type*)
    [MulAction Gᵐᵒᵖ P] (x : MulAction.orbitRel.Quotient B.op P) (f : P → k) :
    f ∈ associatedLineBundle U l P x ↔
      (∀ p, Quotient.mk (MulAction.orbitRel B.op P) p ≠ x → f p = 0) ∧
        ∀ (p : P) (b : B), f (MulOpposite.op (b : G) • p) = (((l b)⁻¹ : kˣ) : k) * f p := by
  simp only [associatedLineBundle, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, sub_eq_zero]

/-- A fibre of `P ×^B k_λ̄` is at most a line: a section over the orbit of `p` vanishing at `p`
vanishes. -/
theorem associatedLineBundle_eq_zero_of_apply_eq_zero (U : Subgroup B) [U.Normal]
    (l : B ⧸ U →* kˣ) {P : Type*} [MulAction Gᵐᵒᵖ P] (p : P) {f : P → k}
    (hf : f ∈ associatedLineBundle U l P (Quotient.mk (MulAction.orbitRel B.op P) p))
    (h0 : f p = 0) : f = 0 := by
  rw [mem_associatedLineBundle_iff] at hf
  funext q
  by_cases hq : Quotient.mk (MulAction.orbitRel B.op P) q = Quotient.mk _ p
  · obtain ⟨c, rfl⟩ := Quotient.exact hq
    have hb : (c : Gᵐᵒᵖ).unop ∈ B := c.2
    have e : f ((c : Gᵐᵒᵖ) • p) = (((l ((⟨_, hb⟩ : B) : B ⧸ U))⁻¹ : kˣ) : k) * f p :=
      hf.2 p ⟨_, hb⟩
    show f ((c : Gᵐᵒᵖ) • p) = 0
    rw [e, h0, mul_zero]
  · exact hf.1 q hq

/-- `λ̄` is pulled back from `T = B/U`: `U` acts trivially on the sections of `P ×^B k_λ̄`. -/
theorem associatedLineBundle_apply_smul_of_mem (U : Subgroup B) [U.Normal] (l : B ⧸ U →* kˣ)
    {P : Type*} [MulAction Gᵐᵒᵖ P] {x : MulAction.orbitRel.Quotient B.op P} {f : P → k}
    (hf : f ∈ associatedLineBundle U l P x) (p : P) (u : B) (hu : u ∈ U) :
    f (MulOpposite.op (u : G) • p) = f p := by
  rw [((mem_associatedLineBundle_iff U l P x f).1 hf).2 p u, (QuotientGroup.eq_one_iff u).2 hu,
    map_one, inv_one, Units.val_one, one_mul]

/-- Test (Borel–Weil for `G = B = T`): on the one-point flag variety `T/T` the sections of
`O(λ)` form the `T`-module `k_λ` under left translation, `f(g⁻¹h) = λ(g) f(h)`. -/
theorem lineBundle_top_weight {T : Type*} [CommGroup T] {U : Subgroup (⊤ : Subgroup T)}
    [U.Normal] (l : (⊤ : Subgroup T) ⧸ U →* kˣ) {x : FlagVariety (⊤ : Subgroup T)} {f : T → k}
    (hf : f ∈ lineBundle U l x) (g h : T) :
    f (g⁻¹ * h) = (l (QuotientGroup.mk ⟨g, Subgroup.mem_top g⟩) : k) * f h := by
  unfold lineBundle at hf
  have hf' := ((mem_associatedLineBundle_iff U l T x f).1 hf).2 h ⟨g, Subgroup.mem_top g⟩⁻¹
  have e : MulOpposite.op (((⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup T))⁻¹ : (⊤ : Subgroup T)) :
      T) • h = g⁻¹ * h := by
    simp only [InvMemClass.coe_inv, MulOpposite.op_inv, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_inv, MulOpposite.unop_op, mul_comm]
  rw [← e, hf', QuotientGroup.mk_inv, map_inv, inv_inv]

open scoped Classical in
/-- Degenerate case `λ = 0`: `O(0)` is trivial, the indicator of the coset `gB` lies in its fibre
over `gB`. -/
theorem indicator_mem_lineBundle_one (U : Subgroup B) [U.Normal] (g : G) :
    (fun h : G => if (h : FlagVariety B) = g then (1 : k) else 0) ∈
      lineBundle U (1 : B ⧸ U →* kˣ) (g : FlagVariety B) := by
  unfold lineBundle
  rw [mem_associatedLineBundle_iff]
  refine ⟨fun p hp => if_neg hp, fun p b => ?_⟩
  have hpb : ((MulOpposite.op (b : G) • p : G) : FlagVariety B) = (p : FlagVariety B) := by
    rw [op_smul_eq_mul, QuotientGroup.eq, mul_inv_rev, inv_mul_cancel_right]
    exact inv_mem b.2
  simp only [hpb, MonoidHom.one_apply, inv_one, Units.val_one, one_mul]

/-- On a free orbit, `p·x = p·y` forces `x = y`. -/
theorem eq_of_op_smul_eq_op_smul {P : Type*} [MulAction Gᵐᵒᵖ P] {p : P}
    (hfree : ∀ g : G, MulOpposite.op g • p = p → g = 1) {x y : G}
    (h : MulOpposite.op x • p = MulOpposite.op y • p) : x = y := by
  have e := congrArg (fun q => MulOpposite.op y⁻¹ • q) h
  simp only [smul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one,
    one_smul] at e
  exact mul_inv_eq_one.1 (hfree _ e)

/-- Test (Ginzburg's restriction to fibres): if `G` acts freely at `p`, pulling back along
`h ↦ p·h` sends the fibre of `L_λ` over `[p·g]` into the fibre of `O(λ)` over `gB`. -/
theorem associatedLineBundle_pullback_mem_lineBundle (U : Subgroup B) [U.Normal]
    (l : B ⧸ U →* kˣ) {P : Type*} [MulAction Gᵐᵒᵖ P] (p : P)
    (hfree : ∀ g : G, MulOpposite.op g • p = p → g = 1) (g : G) {f : P → k}
    (hf : f ∈ associatedLineBundle U l P
      (Quotient.mk (MulAction.orbitRel B.op P) (MulOpposite.op g • p))) :
    (fun h : G => f (MulOpposite.op h • p)) ∈ lineBundle U l (g : FlagVariety B) := by
  obtain ⟨hs, he⟩ := (mem_associatedLineBundle_iff U l P _ f).1 hf
  refine (mem_associatedLineBundle_iff U l G _ _).2
    ⟨fun h hh => hs _ fun e => hh ?_, fun h b => ?_⟩
  · obtain ⟨c, hc⟩ := Quotient.exact e
    have hcB : MulOpposite.unop (c : Gᵐᵒᵖ) ∈ B := c.2
    have h1 : MulOpposite.op (g * MulOpposite.unop (c : Gᵐᵒᵖ)) • p = MulOpposite.op h • p := by
      rw [MulOpposite.op_mul, mul_smul, MulOpposite.op_unop]
      exact hc
    obtain rfl := eq_of_op_smul_eq_op_smul hfree h1
    show ((g * MulOpposite.unop (c : Gᵐᵒᵖ) : G) : G ⧸ B) = (g : G ⧸ B)
    rw [QuotientGroup.eq, mul_inv_rev, inv_mul_cancel_right]
    exact inv_mem hcB
  · show f (MulOpposite.op (h * b) • p) = _ * f (MulOpposite.op h • p)
    rw [MulOpposite.op_mul, mul_smul]
    exact he _ b

/-- Rank one: if `B` acts freely at `p` (and `k ≠ 0`), the fibre of `L_λ` over `[p]` is nonzero;
it contains `p·b ↦ λ̄(b)⁻¹`. -/
theorem associatedLineBundle_ne_bot [Nontrivial k] (U : Subgroup B) [U.Normal]
    (l : B ⧸ U →* kˣ) {P : Type*} [MulAction Gᵐᵒᵖ P] (p : P)
    (hfree : ∀ b : B, MulOpposite.op (b : G) • p = p → b = 1) :
    associatedLineBundle U l P (Quotient.mk (MulAction.orbitRel B.op P) p) ≠ ⊥ := by
  classical
  have inj : ∀ b c : B, MulOpposite.op (b : G) • p = MulOpposite.op (c : G) • p → b = c := by
    intro b c h
    have e := congrArg (fun q => MulOpposite.op (c : G)⁻¹ • q) h
    simp only [smul_smul, ← MulOpposite.op_mul, mul_inv_cancel, MulOpposite.op_one,
      one_smul] at e
    exact mul_inv_eq_one.1 (hfree (b * c⁻¹) e)
  obtain ⟨f, hfapp⟩ : ∃ f : P → k, ∀ q, f q =
      if h : ∃ b : B, MulOpposite.op (b : G) • p = q then (((l h.choose)⁻¹ : kˣ) : k) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hp : ∃ b : B, MulOpposite.op (b : G) • p = p := ⟨1, by
    rw [OneMemClass.coe_one, MulOpposite.op_one, one_smul]⟩
  have hfp : f p = 1 := by
    rw [hfapp, dif_pos hp, inj hp.choose 1 (by rw [hp.choose_spec, OneMemClass.coe_one,
      MulOpposite.op_one, one_smul]), QuotientGroup.mk_one, map_one, inv_one, Units.val_one]
  have hf : f ∈ associatedLineBundle U l P (Quotient.mk (MulAction.orbitRel B.op P) p) := by
    rw [mem_associatedLineBundle_iff]
    refine ⟨fun q hq => (hfapp q).trans (dif_neg ?_), fun q b => ?_⟩
    · rintro ⟨b, rfl⟩
      exact hq (Quotient.sound ⟨⟨MulOpposite.op (b : G), b.2⟩, rfl⟩)
    · by_cases hq : ∃ c : B, MulOpposite.op (c : G) • p = q
      · obtain ⟨c, rfl⟩ := hq
        have h' : ∃ b' : B, MulOpposite.op (b' : G) • p =
            MulOpposite.op (b : G) • MulOpposite.op (c : G) • p :=
          ⟨c * b, by rw [smul_smul, ← MulOpposite.op_mul, Subgroup.coe_mul]⟩
        have hc : ∃ c' : B, MulOpposite.op (c' : G) • p = MulOpposite.op (c : G) • p := ⟨c, rfl⟩
        have e1 : h'.choose = c * b := inj _ _ (by
          rw [h'.choose_spec, smul_smul, ← MulOpposite.op_mul, Subgroup.coe_mul])
        have e2 : hc.choose = c := inj _ _ hc.choose_spec
        rw [hfapp, hfapp, dif_pos h', dif_pos hc, e1, e2, QuotientGroup.mk_mul, map_mul, mul_inv,
          Units.val_mul, mul_comm]
      · rw [hfapp, hfapp, dif_neg hq, dif_neg, mul_zero]
        rintro ⟨b', hb'⟩
        refine hq ⟨b' * b⁻¹, ?_⟩
        rw [Subgroup.coe_mul, MulOpposite.op_mul, mul_smul, hb', smul_smul,
          ← MulOpposite.op_mul, Subgroup.coe_inv, mul_inv_cancel, MulOpposite.op_one, one_smul]
  intro hbot
  rw [hbot, Submodule.mem_bot] at hf
  have h1 := congr_fun hf p
  rw [hfp, Pi.zero_apply] at h1
  exact one_ne_zero h1

open scoped Classical in
/-- Degenerate case `λ = 1`: `L_1` is trivial, the indicator of an orbit lies in its fibre. -/
theorem orbitIndicator_mem_associatedLineBundle_one (U : Subgroup B) [U.Normal] {P : Type*}
    [MulAction Gᵐᵒᵖ P] (x : MulAction.orbitRel.Quotient B.op P) :
    (fun q : P => if Quotient.mk (MulAction.orbitRel B.op P) q = x then (1 : k) else 0) ∈
      associatedLineBundle U (1 : B ⧸ U →* kˣ) P x := by
  rw [mem_associatedLineBundle_iff]
  refine ⟨fun q hq => if_neg hq, fun q b => ?_⟩
  have hq : Quotient.mk (MulAction.orbitRel B.op P) (MulOpposite.op (b : G) • q) =
      Quotient.mk _ q := Quotient.sound ⟨⟨MulOpposite.op (b : G), b.2⟩, rfl⟩
  simp only [hq, MonoidHom.one_apply, inv_one, Units.val_one, one_mul]

end FlagVariety

namespace HopfAlgebra

/-- `Lie(μ₂) = 0` in characteristic `0`: `Hom(ℤ/2, ℚ) = 0`. -/
theorem SplitTorusLie.subsingleton_rat_zmod_two :
    Subsingleton (SplitTorusLie ℚ (ZMod 2)) := by
  have hx : ∀ y : ZMod 2, y + y = 0 := by decide
  have key : ∀ (h : ZMod 2 →+ ℚ) (x : ZMod 2), h x = 0 := fun h x => by
    have h2 : (2 : ℚ) * h x = 0 := by rw [two_mul, ← map_add, hx, map_zero]
    simpa only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or] using h2
  exact ⟨fun f g => AddMonoidHom.ext fun x => by rw [key f x, key g x]⟩

/-- `Lie(μ₂) ≠ 0` in characteristic `2` (`μ₂` is not reduced): `Hom(ℤ/2, 𝔽₂) ≠ 0`. -/
theorem SplitTorusLie.nontrivial_zmod_two : Nontrivial (SplitTorusLie (ZMod 2) (ZMod 2)) :=
  ⟨⟨AddMonoidHom.id _, 0, fun h => by
    simpa only [AddMonoidHom.id_apply, AddMonoidHom.zero_apply, one_ne_zero] using
      DFunLike.congr_fun h (1 : ZMod 2)⟩⟩

namespace SplitReductiveGroup

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type u} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y)

/-- The torus law of a section of `O(λ)`: `f(gt) = λ(t)⁻¹ f(g)` at every point. -/
theorem inducedModule_torus_apply {b : G.rootDatum.Base} {l : X} {f : H}
    (hf : f ∈ G.inducedModule b l) (R : CommAlgCat.{u} k) (g : Points k H R)
    (t : Multiplicative X →* R) :
    (g * torusPoint (G.torus : H →ₐ[k] AddMonoidAlgebra k X) t).val.ofConv f =
      t (Multiplicative.ofAdd (-l)) * g.val.ofConv f := by
  have h := Submodule.mem_iInf _ |>.1 (Submodule.mem_iInf _ |>.1
    (Submodule.mem_iInf _ |>.1 (Submodule.mem_inf.1 hf).2 R) g) t
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h
  simpa only [Units.val_mul, ofAdd_neg, AlgHom.toLinearMap_apply, LinearMap.smul_apply,
    smul_eq_mul] using h

/-- The restriction to `T` of a section `f` of `O(λ)` is `ε(f) e^{-λ}`, so `T` acts on it by the
weight `λ` under left translation (the sign of the normalisation). -/
theorem torus_apply_of_mem_inducedModule {b : G.rootDatum.Base} {l : X} {f : H}
    (hf : f ∈ G.inducedModule b l) :
    (G.torus : H →ₐ[k] AddMonoidAlgebra k X) f =
      AddMonoidAlgebra.single (-l) (Coalgebra.counit f) := by
  have h := G.inducedModule_torus_apply hf (CommAlgCat.of k (AddMonoidAlgebra k X)) 1
    (AddMonoidAlgebra.of k X)
  rw [one_mul] at h
  have hl : AddMonoidAlgebra.lift k (AddMonoidAlgebra k X) X (AddMonoidAlgebra.of k X) =
      AlgHom.id k _ :=
    AddMonoidAlgebra.algHom_ext (fun x => by
      simp only [AddMonoidAlgebra.lift_single, AddMonoidAlgebra.of_apply, toAdd_ofAdd, one_smul,
        AlgHom.coe_id, id_eq]) (Subsingleton.elim _ _)
  have h' : AddMonoidAlgebra.lift k (AddMonoidAlgebra k X) X (AddMonoidAlgebra.of k X)
      ((G.torus : H →ₐ[k] AddMonoidAlgebra k X) f) =
      AddMonoidAlgebra.of k X (Multiplicative.ofAdd (-l)) *
        algebraMap k (AddMonoidAlgebra k X) (Coalgebra.counit f) := h
  rw [hl, AlgHom.id_apply] at h'
  rw [h', Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, AddMonoidAlgebra.of_apply,
    AddMonoidAlgebra.smul_single', mul_one]
  rfl

/-- Degenerate case: the constant `1` is a section of the trivial bundle `O(0)`. -/
theorem one_mem_inducedModule_zero (b : G.rootDatum.Base) : (1 : H) ∈ G.inducedModule b 0 := by
  simp only [inducedModule, Subgroup.mem_map, MonoidHom.mem_ker, Units.val_mul, iInf_exists,
    neg_zero, ofAdd_zero, map_one, one_smul, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, LinearMap.sub_apply, AlgHom.toLinearMap_apply, sub_self, implies_true,
    and_self]

/-- Non-instance: for `λ ≠ 0` the constant `1` is not a section of `O(λ)`. -/
theorem one_notMem_inducedModule [Nontrivial k] (b : G.rootDatum.Base) {l : X} (hl : l ≠ 0) :
    (1 : H) ∉ G.inducedModule b l := by
  intro h
  have h1 := G.torus_apply_of_mem_inducedModule h
  rw [map_one, Bialgebra.counit_one, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.single_left_inj one_ne_zero] at h1
  exact hl (neg_eq_zero.1 h1.symm)

/-- For `ν` dominant, `H⁰(ν) ⊆ V_ν` (in fact equal: `ν₊ = ν`). -/
theorem inducedModule_le_standardModule (b : G.rootDatum.Base) {ν : X} (hν : b.IsDominant ν) :
    G.inducedModule b ν ≤ G.standardModule b ν :=
  le_iSup₂ (f := fun μ (_ : b.IsDominant μ ∧ ∃ w : G.rootDatum.weylGroup, w • ν = μ) =>
    G.inducedModule b μ) ν ⟨hν, 1, one_smul _ _⟩

/-- Degenerate case: `V_0` contains the constants (`V_0 = k`). -/
theorem one_mem_standardModule_zero (b : G.rootDatum.Base) : (1 : H) ∈ G.standardModule b 0 :=
  G.inducedModule_le_standardModule b (fun i _ => by
    simp only [map_zero, LinearMap.zero_apply, le_refl]) (G.one_mem_inducedModule_zero b)

/-- `V_ν` depends only on the `W`-orbit of `ν`: `V_{wν} = V_ν`. -/
theorem standardModule_smul (b : G.rootDatum.Base) (w : G.rootDatum.weylGroup) (ν : X) :
    G.standardModule b (w • ν) = G.standardModule b ν := by
  unfold standardModule
  refine le_antisymm (iSup₂_le fun μ hμ => ?_) (iSup₂_le fun μ hμ => ?_)
  · obtain ⟨hd, w', hw'⟩ := hμ
    exact le_iSup₂_of_le (f := fun μ (_ : b.IsDominant μ ∧
      ∃ w : G.rootDatum.weylGroup, w • ν = μ) => G.inducedModule b μ) μ
      ⟨hd, w' * w, by rw [mul_smul, hw']⟩ le_rfl
  · obtain ⟨hd, w', hw'⟩ := hμ
    exact le_iSup₂_of_le (f := fun μ (_ : b.IsDominant μ ∧
      ∃ w' : G.rootDatum.weylGroup, w' • (w • ν) = μ) => G.inducedModule b μ) μ
      ⟨hd, w' * w⁻¹, by rw [mul_smul, inv_smul_smul, hw']⟩ le_rfl

/-- `T(R) ⊆ G(R)` is commutative: convolution products of algebra maps through `T` commute. -/
theorem convMul_comp_torus_comm {R : Type*} [CommRing R] [Algebra k R]
    (φ ψ : AddMonoidAlgebra k X →ₐ[k] R) :
    WithConv.toConv (φ.comp (G.torus : H →ₐ[k] AddMonoidAlgebra k X)) *
        WithConv.toConv (ψ.comp (G.torus : H →ₐ[k] AddMonoidAlgebra k X)) =
      WithConv.toConv (ψ.comp (G.torus : H →ₐ[k] AddMonoidAlgebra k X)) *
        WithConv.toConv (φ.comp (G.torus : H →ₐ[k] AddMonoidAlgebra k X)) := by
  apply WithConv.ofConv_injective
  rw [← AlgHom.convMul_comp_bialgHom_distrib (WithConv.toConv φ) (WithConv.toConv ψ) G.torus,
    ← AlgHom.convMul_comp_bialgHom_distrib (WithConv.toConv ψ) (WithConv.toConv φ) G.torus,
    mul_comm]

/-- `T(R) ⊆ B(R)`: the cocharacter `2ρ^∨` centralises `T`, so the limit exists. -/
theorem torusPoint_mem_borelSubgroup (b : G.rootDatum.Base) {R : Type*} [CommRing R]
    [Algebra k R] (t : Multiplicative X →* R) :
    torusPoint (G.torus : H →ₐ[k] AddMonoidAlgebra k X) t ∈ G.borelSubgroup b R := by
  have hconj : conjByCocharacter ((G.cocharacter (∑ᶠ (i) (_ : b.IsPos i),
      G.rootDatum.coroot i)).comp G.torus) R
        (torusPoint (G.torus : H →ₐ[k] AddMonoidAlgebra k X) t) =
      pointsMap k H (IsScalarTower.toAlgHom k R (LaurentPolynomial R))
        (torusPoint (G.torus : H →ₐ[k] AddMonoidAlgebra k X) t) := by
    rw [conjByCocharacter, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      mul_inv_eq_iff_eq_mul]
    apply Units.ext
    exact G.convMul_comp_torus_comm ((AddMonoidAlgebra.lift k (LaurentPolynomial R) ℤ
      (AddMonoidAlgebra.of R ℤ)).comp (G.cocharacter (∑ᶠ (i) (_ : b.IsPos i),
        G.rootDatum.coroot i) : AddMonoidAlgebra k X →ₐ[k] _))
      ((IsScalarTower.toAlgHom k R (LaurentPolynomial R)).comp (AddMonoidAlgebra.lift k R X t))
  refine ⟨pointsMap k H (IsScalarTower.toAlgHom k R (Polynomial R))
    (torusPoint (G.torus : H →ₐ[k] AddMonoidAlgebra k X) t), ?_⟩
  show _ = conjByCocharacter _ R _
  rw [hconj]
  apply Units.ext
  apply WithConv.ofConv_injective
  show (((Polynomial.toLaurentAlg (R := R)).restrictScalars k).comp
      (IsScalarTower.toAlgHom k R (Polynomial R))).comp ((AddMonoidAlgebra.lift k R X t).comp
        (G.torus : H →ₐ[k] AddMonoidAlgebra k X)) =
    (IsScalarTower.toAlgHom k R (LaurentPolynomial R)).comp ((AddMonoidAlgebra.lift k R X t).comp
      (G.torus : H →ₐ[k] AddMonoidAlgebra k X))
  congr 1
  exact AlgHom.ext fun r => (Polynomial.toLaurentAlg (R := R)).commutes r

/-- A point `t ∈ T(k[ε])` with `t ≡ 1 mod ε` lies in `Lie(G) = ker(G(k[ε]) → G(k))`. -/
theorem torusPoint_mem_lieAlgebra (t : Multiplicative X →* DualNumber k)
    (ht : ∀ χ, TrivSqZeroExt.fst (t χ) = 1) :
    (torusPoint (G.torus : H →ₐ[k] AddMonoidAlgebra k X) t :
        (convPointsFunctor k H).obj (.of k (DualNumber k))) ∈
      AlgebraicGeometry.AffineGroupScheme.lieAlgebra (convPointsFunctor k H) := by
  show pointsMap k H (TrivSqZeroExt.fstHom k k k)
    (torusPoint (G.torus : H →ₐ[k] AddMonoidAlgebra k X) t) = 1
  apply Units.ext
  apply WithConv.ofConv_injective
  show (TrivSqZeroExt.fstHom k k k).comp ((AddMonoidAlgebra.lift k (DualNumber k) X t).comp
    (G.torus : H →ₐ[k] AddMonoidAlgebra k X)) =
      (Algebra.ofId k k).comp (Bialgebra.counitAlgHom k H)
  have key : (TrivSqZeroExt.fstHom k k k).comp (AddMonoidAlgebra.lift k (DualNumber k) X t) =
      (Algebra.ofId k k).comp (Bialgebra.counitAlgHom k (AddMonoidAlgebra k X)) := by
    refine AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)
    simp only [AlgHom.coe_comp, Function.comp_apply, AddMonoidAlgebra.lift_single, one_smul,
      TrivSqZeroExt.fstHom_apply, Algebra.ofId_self, AlgHom.id_comp, Bialgebra.counitAlgHom_apply,
      AddMonoidAlgebra.isGroupLikeElem_single_one, IsGroupLikeElem.counit_eq_one]
    exact ht _
  refine AlgHom.ext fun h => ?_
  have e := AlgHom.congr_fun key (G.torus h)
  simp only [AlgHom.coe_comp, Function.comp_apply, TrivSqZeroExt.fstHom_apply, Algebra.ofId_self,
    AlgHom.id_comp, Bialgebra.counitAlgHom_apply, CoalgHomClass.counit_comp_apply,
    BialgHom.coe_toAlgHom] at e ⊢
  exact e

/-- `torusLiePoint d` is the point `1 + d(χ)ε` of `T(k[ε])`: at a coordinate `f` of `G`
restricting to `e^χ` on `T` it takes the value `1 + d(χ)ε`. -/
theorem torusLiePoint_apply (d : SplitTorusLie k X) {f : H} {χ : X}
    (hf : (G.torus : H →ₐ[k] AddMonoidAlgebra k X) f = AddMonoidAlgebra.single χ 1) :
    (G.torusLiePoint d).val.ofConv f = 1 + TrivSqZeroExt.inr (d χ) := by
  show AddMonoidAlgebra.lift k (DualNumber k) X _ ((G.torus : H →ₐ[k] AddMonoidAlgebra k X) f) = _
  rw [hf, AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- `𝔱_k ⊆ Lie(G)`: `d ↦ 1 + dε` lands in `ker(G(k[ε]) → G(k))`. -/
theorem torusLiePoint_mem_lieAlgebra (d : SplitTorusLie k X) :
    (G.torusLiePoint d : (convPointsFunctor k H).obj (.of k (DualNumber k))) ∈
      AlgebraicGeometry.AffineGroupScheme.lieAlgebra (convPointsFunctor k H) :=
  G.torusPoint_mem_lieAlgebra _ fun χ => by
    show TrivSqZeroExt.fst ((1 : DualNumber k) + TrivSqZeroExt.inr (d (Multiplicative.toAdd χ))) = 1
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one, TrivSqZeroExt.fst_inr, add_zero]

/-- `𝔱_k ⊆ 𝔟_k`: `d ↦ 1 + dε` lands in `B(k[ε])` (and in `Lie(G)`), so `t_k ⊆ b_k`. -/
theorem torusLiePoint_mem_borelSubgroup (b : G.rootDatum.Base) (d : SplitTorusLie k X) :
    G.torusLiePoint d ∈ G.borelSubgroup b (DualNumber k) :=
  G.torusPoint_mem_borelSubgroup b _

/-- Characterisation, stated and not proved (proof difficulty): `H⁰(λ)` is a sub-`G`-module of
`k[G]` under left translation, i.e. a left subcomodule: `Δ f ∈ k[G] ⊗ H⁰(λ)` for `f ∈ H⁰(λ)`
(Jantzen I.3.3). -/
def InducedModuleComulMemRange : Prop :=
  ∀ (b : G.rootDatum.Base) (l : X) (f : H), f ∈ G.inducedModule b l →
    Coalgebra.comul (R := k) f ∈
      LinearMap.range (TensorProduct.map (LinearMap.id : H →ₗ[k] H)
        (G.inducedModule b l).subtype)

end SplitReductiveGroup

namespace SplitReductiveGroup

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type u} [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X]
  [Module.Finite ℤ Y] (G : SplitReductiveGroup k H ι X Y)

/-- Characterisation, stated and not proved (proof difficulty): over a field `k`, `H⁰(λ) ≠ 0` iff
`λ` is dominant (Jantzen II.2.6); it separates `U⁻` from `U⁺` (antidominant). -/
def InducedModuleNeBotIffDominant : Prop :=
  ∀ (b : G.rootDatum.Base) (l : X), G.inducedModule b l ≠ ⊥ ↔ b.IsDominant l

end SplitReductiveGroup

end HopfAlgebra
