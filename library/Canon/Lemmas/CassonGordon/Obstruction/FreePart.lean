/-
The defect of the free part of a closed model.
-/
import Canon.Lemmas.CassonGordon.Signature.Cut
import Canon.Lemmas.CassonGordon.Signature.FiniteQuotient
import Canon.Lemmas.CassonGordon.Signature.InducedPiece
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# The defect of the free part

The free part `U` of a closed model is made of the translates of one piece, kept by a subgroup
`K` of order `p`, which is the quotient of the complement `W` of the fixed points of a closed
manifold `P` by a subgroup `H` of a group `Γ`, the generator `γ` of `Γ / H` going to that of `K`.
By transfer the defect of `U` is the index of `K` times the difference of the signatures on the
classes fixed by `H` and `p` times that on those fixed by `Γ`.

## Main results

* `Knot.CassonGordon.freePart_defect`.
-/

open Set Pointwise AlgebraicTopology LinearMap.BilinForm Polynomial

noncomputable section

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The average over the powers of an endomorphism whose `p`-th power is the identity on an
invariant subspace cuts out the vectors it fixes. -/
theorem map_aeval_geom_sum {A : Submodule ℚ V} {T : Module.End ℚ V} (hT : ∀ x ∈ A, T x ∈ A)
    {p : ℕ} (hp : 0 < p) (hTp : ∀ x ∈ A, (T ^ p) x = x) :
    A.map (aeval T (C ((p : ℚ)⁻¹) * ∑ i ∈ Finset.range p, X ^ i)) =
      A ⊓ LinearMap.ker (T - 1) := by
  have hval : ∀ x, aeval T (C ((p : ℚ)⁻¹) * ∑ i ∈ Finset.range p, X ^ i) x =
      (p : ℚ)⁻¹ • ∑ i ∈ Finset.range p, (T ^ i) x := fun x => by
    simp [Module.algebraMap_end_apply, LinearMap.sum_apply, Finset.smul_sum]
  have hpow : ∀ (i : ℕ), ∀ x ∈ A, (T ^ i) x ∈ A := fun i => by
    induction i with
    | zero => exact fun x hx => by simpa using hx
    | succ i ih => exact fun x hx => by rw [pow_succ']; exact hT _ (ih x hx)
  refine le_antisymm ?_ fun x hx => ⟨x, hx.1, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hval]
    refine ⟨A.smul_mem _ (A.sum_mem fun i _ => hpow i x hx), ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul, map_sum, smul_eq_zero]
    refine Or.inr ?_
    have h : ∀ i, (T - 1) ((T ^ i) x) = (T ^ (i + 1)) x - (T ^ i) x := fun i => by
      rw [LinearMap.sub_apply, pow_succ' T i]
      rfl
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_range_sub fun i => (T ^ i) x, hTp x hx]
    simp
  · have h1 : T x = x := sub_eq_zero.1 hx.2
    have hi : ∀ i, (T ^ i) x = x := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ', Module.End.mul_apply, ih, h1]
    rw [hval, Finset.sum_congr rfl fun i _ => hi i, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hp.ne'), one_smul]

/-- The classes fixed by a cyclic subgroup are those fixed by its generator. -/
theorem fixedPart_zpowers {G : Type*} [CommGroup G] (ρ : Representation ℚ G V) (g : G) :
    fixedPart (Subgroup.zpowers g) ρ = LinearMap.ker (ρ g - 1) := by
  ext x
  refine ⟨fun h => sub_eq_zero.2 (h ⟨g, Subgroup.mem_zpowers g⟩), fun h => ?_⟩
  have hx : ρ g x = x := sub_eq_zero.1 h
  rintro ⟨l, i, rfl⟩
  let S : Subgroup G :=
    { carrier := {l | ρ l x = x}
      mul_mem' := fun {a b} (ha : ρ a x = x) (hb : ρ b x = x) => by
        show ρ (a * b) x = x
        rw [map_mul, Module.End.mul_apply, hb, ha]
      one_mem' := by
        show ρ 1 x = x
        rw [map_one, Module.End.one_apply]
      inv_mem' := fun {a} (ha : ρ a x = x) => by
        show ρ a⁻¹ x = x
        conv_lhs => rw [← ha, ρ.inv_self_apply] }
  exact S.zpow_mem hx i

end LinearMap.BilinForm

namespace Knot.CassonGordon

/-- **The defect of the free part.** -/
theorem freePart_defect {G : Type} [CommGroup G] [Fintype G] {X : Type} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] [MulAction G X] [ContinuousConstSMul G X] {n : ℕ}
    {O : singularChain X n → X → Prop} (hO : IsOrientation O)
    (hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) O O)
    {Γ : Type} [CommGroup Γ] [Fintype Γ] {P : Type} [TopologicalSpace P] [T2Space P]
    [CompactSpace P] [MulAction Γ P] [ContinuousConstSMul Γ P]
    {OP : singularChain P n → P → Prop} (hOP : IsOrientation OP)
    (hn : n ≠ 0) {k : ℕ} (hk : k + k = n) (he : Even k)
    (Hs : Subgroup Γ) [Fintype Hs] {γ : Γ} (hgen : Hs ⊔ Subgroup.zpowers γ = ⊤)
    {k₀ : G} [Fintype (Subgroup.zpowers k₀)] (hγ : γ ^ orderOf k₀ ∈ Hs)
    {W : Set P} {π : C(↥W, X)} (hπ : _root_.CassonGordon.IsOrbitMap W π Hs)
    (hor : MapsOrientation (subsetInclusion W) (pullbackOrientation π O) OP)
    (hW : ∀ x ∈ W, γ • x ∈ W) (hWtop : classesIn W k = ⊤)
    (hπγ : ∀ (x : ↥W) (h : γ • (x : P) ∈ W), π ⟨γ • (x : P), h⟩ = k₀ • π x)
    (hdisj : ∀ g ∉ Subgroup.zpowers k₀, Disjoint (range π) (g • range π)) :
    (Oriented.selfPairing hO hk).signatureOn (classesIn (⋃ g : G, g • range π) k ⊓
        movingPart (Subgroup.zpowers k₀) (cohomologyRep G X k)) -
        ((orderOf k₀ : ℤ) - 1) * (Subgroup.zpowers k₀).index *
          (Oriented.selfPairing hO hk).signatureOn (classesIn (⋃ g : G, g • range π) k ⊓
            fixedPart ⊤ (cohomologyRep G X k)) =
      (Subgroup.zpowers k₀).index *
        ((Oriented.selfPairing hOP hk).signatureOn (fixedPart Hs (cohomologyRep Γ P k)) -
          orderOf k₀ * (Oriented.selfPairing hOP hk).signatureOn
            (fixedPart ⊤ (cohomologyRep Γ P k))) := by
  classical
  have := Oriented.finiteDimensional_middle hO hn hk
  have : ContinuousConstSMul Hs P := ⟨fun l => continuous_const_smul (l : Γ)⟩
  set p := orderOf k₀
  have hp : 0 < p := orderOf_pos k₀
  set B := Oriented.selfPairing hO hk
  set ρ := cohomologyRep G X k
  set A₀ := classesIn (range π) k
  have hB := Oriented.selfPairing_isSymm hO hk he
  have hρ := Oriented.selfPairing_cohomologyRep hO hg hk
  have hopen : IsOpen (range π) := hπ.isLocalHomeomorph.isOpenMap.isOpen_range
  -- the piece is kept by `k₀` and by `γ`
  have hWinv : ∀ (i : ℕ) (x : P), x ∈ W → γ ^ i • x ∈ W := fun i => by
    induction i with
    | zero => exact fun x hx => by simpa using hx
    | succ i ih => exact fun x hx => by rw [pow_succ', mul_smul]; exact hW _ (ih x hx)
  have hW' : ∀ x, γ • x ∈ W → x ∈ W := fun x hx => by
    have h := hWinv (orderOf γ - 1) _ hx
    rwa [smul_smul, ← pow_succ, Nat.sub_add_cancel (orderOf_pos γ), pow_orderOf_eq_one,
      one_smul] at h
  have hk₀ : k₀ • range π = range π := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨_, hπγ x (hW x x.2)⟩
    · rintro ⟨x, rfl⟩
      have hx : γ • (γ⁻¹ • (x : P)) = x := smul_inv_smul γ _
      have hx' : γ⁻¹ • (x : P) ∈ W := hW' _ (by rw [hx]; exact x.2)
      refine ⟨π ⟨_, hx'⟩, mem_range_self _, ?_⟩
      show k₀ • π ⟨_, hx'⟩ = π x
      rw [← hπγ ⟨_, hx'⟩ (by rw [hx]; exact x.2)]
      exact congrArg π (Subtype.ext hx)
  have hKstab : (Subgroup.zpowers k₀) ≤ MulAction.stabilizer G (range π) :=
    Subgroup.zpowers_le.2 hk₀
  have hKU : ∀ h ∈ (Subgroup.zpowers k₀), h • range π = range π := fun h hh => hKstab hh
  have hA : ∀ h ∈ (Subgroup.zpowers k₀), ∀ x ∈ A₀, ρ h x ∈ A₀ := fun h hh x hx => by
    have := cohomologyRep_mem_classesIn h hx
    rwa [hKU h hh] at this
  have horth : ∀ g ∉ (Subgroup.zpowers k₀), ∀ x ∈ A₀, ∀ y ∈ A₀, B x (ρ g y) = 0 := fun g hgK x hx y hy =>
    Oriented.selfPairing_eq_zero_of_disjoint hO hk (hopen.smul g) (hdisj g hgK) hx
      (cohomologyRep_mem_classesIn g hy)
  -- the classes of the free part
  have hcls : classesIn (⋃ g : G, g • range π) k = ⨆ g, A₀.map (ρ g) := by
    have hU : (⋃ g : G, g • range π) = ⋃ q : G ⧸ (Subgroup.zpowers k₀), q.out • range π := by
      refine subset_antisymm (iUnion_subset fun g => ?_)
        (iUnion_subset fun q => subset_iUnion (fun g : G => g • range π) q.out)
      obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.zpowers k₀) g
      refine subset_iUnion_of_subset (g : G ⧸ (Subgroup.zpowers k₀)) ?_
      rw [hh, mul_smul, hKU h h.2]
    rw [hU, classesIn_iUnion_of_pairwise_disjoint (fun q => hopen.smul _) fun q q' hne => ?_,
      iSup_translates_eq (Subgroup.zpowers k₀) hA]
    · exact iSup_congr fun q => (map_cohomologyRep_classesIn q.out _).symm
    · have hq : q.out⁻¹ * q'.out ∉ (Subgroup.zpowers k₀) := fun h => hne (by
        rw [← q.out_eq, ← q'.out_eq]; exact QuotientGroup.eq.2 h)
      show Disjoint (q.out • range π) (q'.out • range π)
      rw [show q'.out • range π = q.out • ((q.out⁻¹ * q'.out) • range π) by
        rw [smul_smul, mul_inv_cancel_left]]
      exact disjoint_smul_set.2 (hdisj _ hq)
  rw [hcls, signatureOn_iSup_translates_inf_movingPart (Subgroup.zpowers k₀) hB hρ hA horth,
    signatureOn_iSup_translates_inf_fixedPart_top (Subgroup.zpowers k₀) hρ hA horth]
  -- transfer
  have hHs : fixedPart (⊤ : Subgroup ↥Hs) (cohomologyRep ↥Hs P k) =
      fixedPart Hs (cohomologyRep Γ P k) := by
    ext x
    exact ⟨fun h l => h ⟨l, trivial⟩, fun h l => h l.1⟩
  have hall := _root_.CassonGordon.signatureOn_classesIn_range_eq hπ hOP hO hor hn hk
  rw [hHs, hWtop, top_inf_eq] at hall
  let fW : C(↥W, ↥W) := ⟨fun x => ⟨γ⁻¹ • (x : P), hW' _ (by rw [smul_inv_smul]; exact x.2)⟩,
    (continuous_const_smul γ⁻¹).comp continuous_subtype_val |>.subtype_mk _⟩
  have hpart := _root_.CassonGordon.signatureOn_map_aeval_eq hπ hOP hO hor hn hk
    (Homeomorph.smul k₀⁻¹) (Homeomorph.smul γ⁻¹) ?_ ?_ fW (fun _ => rfl) (fun y => ?_)
    (C ((p : ℚ)⁻¹) * ∑ i ∈ Finset.range p, Polynomial.X ^ i)
  rotate_left
  · ext y
    show k₀⁻¹ • y ∈ range π ↔ y ∈ range π
    rw [← mem_smul_set_iff_inv_smul_mem, hk₀]
  · ext y
    show γ⁻¹ • y ∈ W ↔ y ∈ W
    exact ⟨fun hy => by have := hW _ hy; rwa [smul_inv_smul] at this,
      fun hy => hW' _ (by rw [smul_inv_smul]; exact hy)⟩
  · show k₀⁻¹ • π y = π (fW y)
    rw [inv_smul_eq_iff, ← hπγ (fW y) (by show γ • (γ⁻¹ • (y : P)) ∈ W; rw [smul_inv_smul]; exact y.2)]
    exact congrArg π (Subtype.ext (smul_inv_smul γ (y : P)).symm)
  have hγfix : fixedPart Hs (cohomologyRep Γ P k) ⊓
      LinearMap.ker (cohomologyRep Γ P k γ - 1) = fixedPart ⊤ (cohomologyRep Γ P k) := by
    ext x
    refine ⟨fun h l => ?_, fun h => ⟨fun l => h ⟨l, trivial⟩, sub_eq_zero.2 (h ⟨γ, trivial⟩)⟩⟩
    have hl : (l : Γ) ∈ Hs ⊔ Subgroup.zpowers γ := by rw [hgen]; trivial
    obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup.1 hl
    have hb' : cohomologyRep Γ P k b x = x := by
      have h2 := h.2
      rw [← fixedPart_zpowers] at h2
      exact h2 ⟨b, hb⟩
    show cohomologyRep Γ P k (l : Γ) x = x
    rw [← hab, map_mul, Module.End.mul_apply, hb']
    exact h.1 ⟨a, ha⟩
  have hfix : B.signatureOn (A₀ ⊓ fixedPart (Subgroup.zpowers k₀) ρ) =
      (Oriented.selfPairing hOP hk).signatureOn (fixedPart ⊤ (cohomologyRep Γ P k)) := by
    rw [fixedPart_zpowers, ← map_aeval_geom_sum (fun x hx => hA k₀ (Subgroup.mem_zpowers k₀) x hx)
      hp fun x _ => by rw [← map_pow, pow_orderOf_eq_one, map_one, Module.End.one_apply], ← hγfix,
      ← map_aeval_geom_sum (fun x hx => ?_) hp fun x hx => ?_]
    · rw [← hHs]
      refine hpart.trans ?_
      rw [hWtop, top_inf_eq]
      rfl
    · intro l
      show cohomologyRep Γ P k (l : Γ) (cohomologyRep Γ P k γ x) = _
      rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]
      exact congrArg _ (hx l)
    · rw [← map_pow]
      exact hx ⟨_, hγ⟩
  have hsplit : B.signatureOn (A₀ ⊓ fixedPart (Subgroup.zpowers k₀) ρ) + B.signatureOn (A₀ ⊓ movingPart (Subgroup.zpowers k₀) ρ) =
      B.signatureOn A₀ := by
    have hsup : (A₀ ⊓ fixedPart (Subgroup.zpowers k₀) ρ) ⊔ (A₀ ⊓ movingPart (Subgroup.zpowers k₀) ρ) = A₀ := by
      refine le_antisymm (sup_le inf_le_left inf_le_left) fun x hx => ?_
      have hm : ρ.asAlgebraHom (MonoidAlgebra.subgroupAverage (Subgroup.zpowers k₀)) x ∈ A₀ := by
        simp only [MonoidAlgebra.subgroupAverage, map_smul, map_sum, ρ.asAlgebraHom_single_one,
          LinearMap.smul_apply, LinearMap.sum_apply]
        exact A₀.smul_mem _ (A₀.sum_mem fun h _ => hA _ h.2 x hx)
      refine Submodule.mem_sup.2 ⟨_, ⟨hm, asAlgebraHom_average_mem (Subgroup.zpowers k₀) x⟩,
        x - ρ.asAlgebraHom (MonoidAlgebra.subgroupAverage (Subgroup.zpowers k₀)) x, ⟨A₀.sub_mem hx hm, ?_⟩,
        add_sub_cancel _ x⟩
      show ρ.asAlgebraHom (MonoidAlgebra.subgroupAverage (Subgroup.zpowers k₀)) _ = 0
      rw [map_sub, asAlgebraHom_average_of_mem (Subgroup.zpowers k₀) (asAlgebraHom_average_mem (Subgroup.zpowers k₀) x), sub_self]
    conv_rhs => rw [← hsup]
    exact (signatureOn_sup hB fun x (hx : x ∈ A₀ ⊓ fixedPart (Subgroup.zpowers k₀) ρ) y
      (hy : y ∈ A₀ ⊓ movingPart (Subgroup.zpowers k₀) ρ) => apply_eq_zero_of_fixed_of_moving (Subgroup.zpowers k₀) hρ hx.2 hy.2).symm
  have hA₀ : B.signatureOn A₀ =
      (Oriented.selfPairing hOP hk).signatureOn (fixedPart Hs (cohomologyRep Γ P k)) := hall
  have hmov : B.signatureOn (A₀ ⊓ movingPart (Subgroup.zpowers k₀) ρ) =
      (Oriented.selfPairing hOP hk).signatureOn (fixedPart Hs (cohomologyRep Γ P k)) -
        (Oriented.selfPairing hOP hk).signatureOn (fixedPart ⊤ (cohomologyRep Γ P k)) := by
    linarith
  rw [hmov, hfix]
  ring

end Knot.CassonGordon
