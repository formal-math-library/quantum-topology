import Canon.AlgebraicTopology.Spectrum.Equivariant.DoubleCoset

open CategoryTheory

universe u

noncomputable section

/-- A `G`-Mackey functor for a finite group `G`: abelian groups `M(H)` for `H ≤ G`, restrictions
`res^H_K`, transfers `tr^H_K` (`K ≤ H`) and conjugations `g⋆ : M(H^g) → M(H)`, subject to unit,
transitivity and interaction conditions, among them the double coset formula, which expresses
the restriction to `L` of a transfer from `K` as a sum over `r ∈ L\H/K` of the composites
`tr^L_{L∩ʳK} ∘ r⋆ ∘ res^K_{L^r∩K}`, for any choice of representatives.
See more: Schwede, Global homotopy theory, Definition 3.4.15.
See more: Greenlees–May, Equivariant stable homotopy theory (Handbook), p. 26, prose.
See more: Hill–Hopkins–Ravenel, On the nonexistence of elements of Kervaire invariant one, Def. 3.1.
See more: Schwede, Global homotopy theory, p. 320, prose (alternative definitions).
See more: Barwick–Dotto–Glasman–Nardin–Shah, General introduction, §Introduction, pp. 1–2, prose.
See more: Greenlees–May, Equivariant stable homotopy theory (Handbook), p. 25, prose.
See more: Lewis–May–Steinberger, Equivariant stable homotopy theory, Remark 6.4.
Catalogue: ht-def-mackey-functor-2. -/
structure MackeyFunctor (G : Type*) [Group G] [Finite G] where
  obj : Subgroup G → Type u
  [addCommGroup : ∀ H, AddCommGroup (obj H)]
  res {K H : Subgroup G} : K ≤ H → obj H →+ obj K
  tr {K H : Subgroup G} : K ≤ H → obj K →+ obj H
  conj (g : G) {K H : Subgroup G} : (∀ x, x ∈ K ↔ g * x * g⁻¹ ∈ H) → obj K →+ obj H
  res_self (H : Subgroup G) : res (le_refl H) = AddMonoidHom.id _
  tr_self (H : Subgroup G) : tr (le_refl H) = AddMonoidHom.id _
  conj_of_mem {H : Subgroup G} (g : G) (hg : g ∈ H) (h : ∀ x, x ∈ H ↔ g * x * g⁻¹ ∈ H) :
    conj g h = AddMonoidHom.id _
  res_res {L K H : Subgroup G} (h₁ : L ≤ K) (h₂ : K ≤ H) :
    (res h₁).comp (res h₂) = res (h₁.trans h₂)
  tr_tr {L K H : Subgroup G} (h₁ : L ≤ K) (h₂ : K ≤ H) : (tr h₂).comp (tr h₁) = tr (h₁.trans h₂)
  conj_conj (g g' : G) {L K H : Subgroup G} (h₁ : ∀ x, x ∈ K ↔ g * x * g⁻¹ ∈ H)
    (h₂ : ∀ x, x ∈ L ↔ g' * x * g'⁻¹ ∈ K) (h₃ : ∀ x, x ∈ L ↔ g * g' * x * (g * g')⁻¹ ∈ H) :
    (conj g h₁).comp (conj g' h₂) = conj (g * g') h₃
  tr_conj (g : G) {K H K' H' : Subgroup G} (hK : ∀ x, x ∈ K' ↔ g * x * g⁻¹ ∈ K)
    (hH : ∀ x, x ∈ H' ↔ g * x * g⁻¹ ∈ H) (h : K ≤ H) (h' : K' ≤ H') :
    (tr h).comp (conj g hK) = (conj g hH).comp (tr h')
  res_conj (g : G) {K H K' H' : Subgroup G} (hK : ∀ x, x ∈ K' ↔ g * x * g⁻¹ ∈ K)
    (hH : ∀ x, x ∈ H' ↔ g * x * g⁻¹ ∈ H) (h : K ≤ H) (h' : K' ≤ H') :
    (res h).comp (conj g hH) = (conj g hK).comp (res h')
  res_tr {K L H : Subgroup G} (hK : K ≤ H) (hL : L ≤ H) (R : Finset G) (hRH : ∀ r ∈ R, r ∈ H)
    (hR : ∀ h ∈ H, ∃! r, r ∈ R ∧ ∃ l ∈ L, ∃ k ∈ K, h = l * r * k) (A B : G → Subgroup G)
    (hA : ∀ r x, x ∈ A r ↔ x ∈ L ∧ r⁻¹ * x * r ∈ K)
    (hB : ∀ r x, x ∈ B r ↔ r * x * r⁻¹ ∈ L ∧ x ∈ K) :
    (res hL).comp (tr hK) = ∑ r ∈ R, (tr fun x hx => ((hA r x).1 hx).1).comp
      ((conj r fun x => by
        rw [hB, hA]; simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]).comp
        (res fun x hx => ((hB r x).1 hx).2))

attribute [instance] MackeyFunctor.addCommGroup

namespace MackeyFunctor

variable {G : Type*} [Group G] [Finite G]

/-- A morphism `f : M → N` of `G`-Mackey functors: homomorphisms `f(H) : M(H) → N(H)` commuting
with all restrictions, transfers and conjugations.
See more: Schwede, Global homotopy theory, p. 320, unnumbered (after Definition 3.4.15).
Catalogue: ht-def-morphism-of-mackey-functors. -/
@[ext]
structure Hom (M N : MackeyFunctor.{u} G) where
  app (H : Subgroup G) : M.obj H →+ N.obj H
  app_res {K H : Subgroup G} (h : K ≤ H) : (app K).comp (M.res h) = (N.res h).comp (app H)
  app_tr {K H : Subgroup G} (h : K ≤ H) : (app H).comp (M.tr h) = (N.tr h).comp (app K)
  app_conj (g : G) {K H : Subgroup G} (hg : ∀ x, x ∈ K ↔ g * x * g⁻¹ ∈ H) :
    (app H).comp (M.conj g hg) = (N.conj g hg).comp (app K)

/-- The category `G-Mack` of `G`-Mackey functors, composition being componentwise.
See more: Schwede, Global homotopy theory, p. 320, unnumbered (after Definition 3.4.15).
Catalogue: ht-def-morphism-of-mackey-functors. -/
instance : Category (MackeyFunctor.{u} G) where
  Hom := Hom
  id M := ⟨fun H => AddMonoidHom.id _, fun _ => rfl, fun _ => rfl, fun _ {_ _} _ => rfl⟩
  comp f g := ⟨fun H => (g.app H).comp (f.app H),
    fun h => by rw [AddMonoidHom.comp_assoc, f.app_res, ← AddMonoidHom.comp_assoc, g.app_res,
      AddMonoidHom.comp_assoc],
    fun h => by rw [AddMonoidHom.comp_assoc, f.app_tr, ← AddMonoidHom.comp_assoc, g.app_tr,
      AddMonoidHom.comp_assoc],
    fun c {_ _} hc => by rw [AddMonoidHom.comp_assoc, f.app_conj, ← AddMonoidHom.comp_assoc,
      g.app_conj, AddMonoidHom.comp_assoc]⟩
  id_comp f := Hom.ext (funext fun H => AddMonoidHom.comp_id (f.app H))
  comp_id f := Hom.ext (funext fun H => AddMonoidHom.id_comp (f.app H))
  assoc f g h := Hom.ext (funext fun H => AddMonoidHom.comp_assoc _ _ _)

end MackeyFunctor

/-- A (commutative) Green functor: a `G`-Mackey functor with a commutative ring structure on each
`M(H)` (a biadditive, associative, commutative, unital `mul`) such that restrictions and
conjugations are ring maps and transfers satisfy Frobenius reciprocity `tr(x · res y) = tr x · y`.
See more: Schwede, Global homotopy theory, p. 320, prose.
See more: Blumberg–Hill, Operadic multiplications in equivariant spectra, Theorem 1.7, prose.
Catalogue: ht-def-green-functor. -/
structure GreenFunctor (G : Type*) [Group G] [Finite G] extends MackeyFunctor.{u} G where
  mul (H : Subgroup G) : obj H →+ obj H →+ obj H
  one (H : Subgroup G) : obj H
  mul_assoc (H : Subgroup G) (x y z : obj H) : mul H (mul H x y) z = mul H x (mul H y z)
  mul_comm (H : Subgroup G) (x y : obj H) : mul H x y = mul H y x
  one_mul (H : Subgroup G) (x : obj H) : mul H (one H) x = x
  res_mul {K H : Subgroup G} (h : K ≤ H) (x y : obj H) :
    res h (mul H x y) = mul K (res h x) (res h y)
  res_one {K H : Subgroup G} (h : K ≤ H) : res h (one H) = one K
  conj_mul (g : G) {K H : Subgroup G} (hg : ∀ x, x ∈ K ↔ g * x * g⁻¹ ∈ H) (x y : obj K) :
    conj g hg (mul K x y) = mul H (conj g hg x) (conj g hg y)
  conj_one (g : G) {K H : Subgroup G} (hg : ∀ x, x ∈ K ↔ g * x * g⁻¹ ∈ H) :
    conj g hg (one K) = one H
  tr_mul_res {K H : Subgroup G} (h : K ≤ H) (x : obj K) (y : obj H) :
    tr h (mul K x (res h y)) = mul H (tr h x) y

namespace MackeyFunctor

variable {G : Type*} [Group G] [Finite G] (M : MackeyFunctor.{u} G)

/-- `t_H M ⊆ M(H)`: the subgroup generated by the transfers from all proper subgroups of `H`.
See more: Schwede, Global homotopy theory, Construction 3.4.16.
Catalogue: ht-con-quotient-h-m-and-the-comparison-homomorphism-m-g. -/
def transferSubgroup (H : Subgroup G) : AddSubgroup (M.obj H) :=
  ⨆ (K : Subgroup G) (h : K < H), (M.tr h.le).range

/-- `τ_H M = M(H)/t_H M`, `M(H)` modulo transfers from proper subgroups.
See more: Schwede, Global homotopy theory, Construction 3.4.16.
Catalogue: ht-con-quotient-h-m-and-the-comparison-homomorphism-m-g. -/
abbrev weylQuotient (H : Subgroup G) : Type u := M.obj H ⧸ M.transferSubgroup H

/-- The conjugation `g⋆ : τ_K M → τ_H M` (`K = H^g`) induced by `g⋆ : M(K) → M(H)`; for `g` in
`N_G(H)` it is the `W_G H`-action on `τ_H M`.
See more: Schwede, Global homotopy theory, Construction 3.4.16.
Catalogue: ht-con-quotient-h-m-and-the-comparison-homomorphism-m-g. -/
def weylQuotientConj (g : G) {K H : Subgroup G} (hg : ∀ x, x ∈ K ↔ g * x * g⁻¹ ∈ H) :
    M.weylQuotient K →+ M.weylQuotient H :=
  QuotientAddGroup.map _ _ (M.conj g hg) <| iSup₂_le fun L hL y hy => by
    obtain ⟨z, rfl⟩ := AddMonoidHom.mem_range.1 hy
    obtain ⟨-, w, hwK, hwL⟩ := SetLike.lt_iff_le_and_exists.1 hL
    have hL' : L.comap (MulAut.conj g⁻¹).toMonoidHom < H := SetLike.lt_iff_le_and_exists.2
      ⟨fun x hx => by
          simpa only [map_inv, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.inv_apply,
            MulAut.conj_symm_apply, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using
            (hg _).1 (hL.le (Subgroup.mem_comap.1 hx)),
        g * w * g⁻¹, (hg w).1 hwK, by
          simpa only [map_inv, MulEquiv.toMonoidHom_eq_coe, mul_assoc, Subgroup.mem_comap,
            MonoidHom.coe_coe, MulAut.inv_apply, MulAut.conj_symm_apply, inv_mul_cancel_left,
            inv_mul_cancel, mul_one] using hwL⟩
    have h₀ : ∀ x, x ∈ L ↔ g * x * g⁻¹ ∈ L.comap (MulAut.conj g⁻¹).toMonoidHom := fun x => by
      simp only [map_inv, MulEquiv.toMonoidHom_eq_coe, mul_assoc, Subgroup.mem_comap,
        MonoidHom.coe_coe, MulAut.inv_apply, MulAut.conj_symm_apply, inv_mul_cancel_left,
        inv_mul_cancel, mul_one]
    have e := DFunLike.congr_fun (M.tr_conj g h₀ hg hL'.le hL.le) z
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply] at e
    exact AddSubgroup.mem_comap.2 (AddSubgroup.mem_iSup_of_mem _
      (AddSubgroup.mem_iSup_of_mem hL' (AddMonoidHom.mem_range.2 ⟨_, e⟩)))

/-- `ψ̄^M_G : M(G) → ∏_{H ≤ G} τ_H M`, whose `H`-component is `M(G) → M(H) → τ_H M`.
See more: Schwede, Global homotopy theory, Construction 3.4.16.
Catalogue: ht-con-quotient-h-m-and-the-comparison-homomorphism-m-g. -/
def comparison : M.obj ⊤ →+ ∀ H, M.weylQuotient H :=
  AddMonoidHom.pi fun _ => (QuotientAddGroup.mk' _).comp (M.res le_top)

/-- The `G`-invariant tuples `(∏_{H ≤ G} τ_H M)^G`, `G` acting through the maps `g⋆`.
See more: Schwede, Global homotopy theory, Construction 3.4.16.
Catalogue: ht-con-quotient-h-m-and-the-comparison-homomorphism-m-g. -/
def invariantTuples : AddSubgroup (∀ H, M.weylQuotient H) where
  carrier := {t | ∀ (g : G) (K H : Subgroup G) (hg : ∀ x, x ∈ K ↔ g * x * g⁻¹ ∈ H),
    M.weylQuotientConj g hg (t K) = t H}
  add_mem' ha hb g K H hg := by simp only [Pi.add_apply, map_add, ha g K H hg, hb g K H hg]
  zero_mem' _ _ _ _ := map_zero _
  neg_mem' ha g K H hg := by simp only [Pi.neg_apply, map_neg, ha g K H hg]

/-- `ψ^M_G : M(G) → (∏_{H ≤ G} τ_H M)^G`, the corestriction of `ψ̄^M_G`.
See more: Schwede, Global homotopy theory, Construction 3.4.16.
Catalogue: ht-con-quotient-h-m-and-the-comparison-homomorphism-m-g. -/
def comparisonInvariant : M.obj ⊤ →+ M.invariantTuples :=
  AddMonoidHom.codRestrict M.comparison _ fun y g K H hg => by
    have hT : ∀ x, x ∈ (⊤ : Subgroup G) ↔ g * x * g⁻¹ ∈ (⊤ : Subgroup G) := fun _ => by
      simp only [Subgroup.mem_top]
    have e := DFunLike.congr_fun (M.res_conj g hg hT (le_top (a := H)) (le_top (a := K))) y
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, M.conj_of_mem g (Subgroup.mem_top g) hT,
      AddMonoidHom.id_apply] at e
    show (QuotientAddGroup.mk (M.conj g hg (M.res le_top y)) : M.weylQuotient H) =
      QuotientAddGroup.mk (M.res le_top y)
    rw [← e]

local notation "W[" H "]" =>
  Subgroup.normalizer (H : Set _) ⧸ Subgroup.subgroupOf H (Subgroup.normalizer (H : Set _))

/-- The `W_G H`-action on `τ_H M`: `[n] • q = n⋆ q` for `n ∈ N_G(H)`, well defined because `h⋆`
is the identity for `h ∈ H`, an action by `g⋆ ∘ g'⋆ = (gg')⋆`.
See more: Schwede, Global homotopy theory, Construction 3.4.16.
Catalogue: ht-con-quotient-h-m-and-the-comparison-homomorphism-m-g. -/
instance weylQuotientAction (H : Subgroup G) : DistribMulAction W[H] (M.weylQuotient H) :=
  DistribMulAction.compHom _ <| QuotientGroup.lift _
    ({ toFun := fun n => M.weylQuotientConj n (Subgroup.mem_normalizer_iff.1 n.2)
       map_one' := AddMonoidHom.ext fun q => QuotientAddGroup.induction_on q fun x =>
        congrArg QuotientAddGroup.mk (DFunLike.congr_fun (M.conj_of_mem 1 H.one_mem _) x)
       map_mul' := fun n n' => AddMonoidHom.ext fun q => QuotientAddGroup.induction_on q fun x =>
        congrArg QuotientAddGroup.mk (DFunLike.congr_fun (M.conj_conj n n' _ _ _) x).symm } :
      Subgroup.normalizer (H : Set G) →* AddMonoid.End (M.weylQuotient H))
    fun n hn => (MonoidHom.mem_ker).2 <| AddMonoidHom.ext fun q =>
      QuotientAddGroup.induction_on q fun x => congrArg QuotientAddGroup.mk
        (DFunLike.congr_fun (M.conj_of_mem (n : G) (Subgroup.mem_subgroupOf.1 hn) _) x)

variable (H : Subgroup G) (N : Type*) [AddCommGroup N] [DistribMulAction W[H] N]

/-- `(ρ_H N)(K) = map_{W_G H}((G/K)^H, N)`: the `W_G H`-equivariant maps from the `H`-fixed
cosets to the `W_G H`-module `N` (`nH` acting on `(G/K)^H` by `s ↦ ns`).
See more: Schwede, Global homotopy theory, proof of Theorem 3.4.22 (i), pp. 325–326.
Catalogue: ht-con-the-g-mackey-functor-rho-h-n-coinduced-from-a-weyl-group-mod. -/
def coinducedValue (K : Subgroup G) : AddSubgroup (MulAction.fixedPoints H (G ⧸ K) → N) where
  carrier := {f | ∀ (n : Subgroup.normalizer (H : Set G)) (s t : MulAction.fixedPoints H (G ⧸ K)),
    (t : G ⧸ K) = (n : G) • (s : G ⧸ K) → f t = (QuotientGroup.mk n : W[H]) • f s}
  add_mem' ha hb n s t h := by simp only [Pi.add_apply, ha n s t h, hb n s t h, smul_add]
  zero_mem' _ _ _ _ := (smul_zero _).symm
  neg_mem' ha n s t h := by simp only [Pi.neg_apply, ha n s t h, smul_neg]

/-- `res^K_L : (ρ_H N)(K) → (ρ_H N)(L)` (`L ≤ K`): precomposition with `(G/L)^H → (G/K)^H`.
See more: Schwede, Global homotopy theory, proof of Theorem 3.4.22 (i), pp. 325–326.
Catalogue: ht-con-the-g-mackey-functor-rho-h-n-coinduced-from-a-weyl-group-mod. -/
def coinducedRes {L K : Subgroup G} (h : L ≤ K) :
    coinducedValue H N K →+ coinducedValue H N L :=
  have hq (g : G) (y : G ⧸ L) :
      Subgroup.quotientMapOfLE h (g • y) = g • Subgroup.quotientMapOfLE h y :=
    QuotientGroup.induction_on y fun _ => rfl
  { toFun := fun f => ⟨fun s => f.1 ⟨Subgroup.quotientMapOfLE h s, MulAction.mem_fixedPoints.2
        fun m => (hq m s).symm.trans (congrArg _ (MulAction.mem_fixedPoints.1 s.2 m))⟩,
      fun n s _ hts => f.2 n _ _ ((congrArg _ hts).trans (hq n s))⟩
    map_zero' := rfl
    map_add' _ _ := rfl }

/-- `tr^K_L : (ρ_H N)(L) → (ρ_H N)(K)` (`L ≤ K`), summation over preimages:
`tr(f)(gK) = Σ f(γL)` over the `H`-fixed `γL` with `γK = gK`.
See more: Schwede, Global homotopy theory, proof of Theorem 3.4.22 (i), pp. 325–326.
Catalogue: ht-con-the-g-mackey-functor-rho-h-n-coinduced-from-a-weyl-group-mod. -/
def coinducedTr {L K : Subgroup G} (h : L ≤ K) :
    coinducedValue H N L →+ coinducedValue H N K :=
  have hq (g : G) (y : G ⧸ L) :
      Subgroup.quotientMapOfLE h (g • y) = g • Subgroup.quotientMapOfLE h y :=
    QuotientGroup.induction_on y fun _ => rfl
  have hn (n : Subgroup.normalizer (H : Set G)) (t : MulAction.fixedPoints H (G ⧸ L)) :
      (n : G) • (t : G ⧸ L) ∈ MulAction.fixedPoints H (G ⧸ L) :=
    MulAction.mem_fixedPoints.2 fun m => by
      have hm : (n : G)⁻¹ * m * n ∈ H := (Subgroup.mem_normalizer_iff''.1 n.2 m).1 m.2
      calc m • (n : G) • (t : G ⧸ L) = (n : G) • (⟨_, hm⟩ : H) • (t : G ⧸ L) := by
            change (m : G) • (n : G) • (t : G ⧸ L) = (n : G) • ((n : G)⁻¹ * m * n) • (t : G ⧸ L)
            simp only [smul_smul, mul_assoc, mul_inv_cancel_left]
        _ = (n : G) • (t : G ⧸ L) := by rw [MulAction.mem_fixedPoints.1 t.2]
  { toFun := fun f => ⟨fun s => ∑ t ∈ (Set.toFinite {t : MulAction.fixedPoints H (G ⧸ L) |
        Subgroup.quotientMapOfLE h t = s}).toFinset, f.1 t, fun n s s' hs => by
      dsimp only
      rw [Finset.smul_sum]
      refine (Finset.sum_nbij' (fun t => ⟨(n : G) • (t : G ⧸ L), hn n t⟩)
        (fun t => ⟨((n⁻¹ : Subgroup.normalizer (H : Set G)) : G) • (t : G ⧸ L), hn n⁻¹ t⟩)
        (fun a ha => ?_) (fun a ha => ?_)
        (fun a _ => Subtype.ext (by simp only [InvMemClass.coe_inv, inv_smul_smul]))
        (fun a _ => Subtype.ext (by simp only [InvMemClass.coe_inv, smul_inv_smul]))
        (fun a _ => (f.2 n a _ rfl).symm)).symm
      · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ha ⊢
        exact (hq _ _).trans ((congrArg ((n : G) • ·) ha).trans hs.symm)
      · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ha ⊢
        rw [hq, ha, hs, Subgroup.coe_inv, inv_smul_smul]⟩
    map_zero' := by
      ext; simp only [ZeroMemClass.coe_zero, Pi.zero_apply, Finset.sum_const_zero]
    map_add' _ _ := by
      ext; simp only [AddSubgroup.coe_add, Pi.add_apply, Finset.sum_add_distrib] }

/-- `γ⋆ : (ρ_H N)(K) → (ρ_H N)(K')` for `K = K'^γ` (`x ∈ K ↔ γxγ⁻¹ ∈ K'`): precomposition with the
`W_G H`-map `(G/K')^H → (G/K)^H`, `aK' ↦ aγK`.
See more: Schwede, Global homotopy theory, proof of Theorem 3.4.22 (i), pp. 325–326.
Catalogue: ht-con-the-g-mackey-functor-rho-h-n-coinduced-from-a-weyl-group-mod. -/
def coinducedConj (γ : G) {K K' : Subgroup G} (hγ : ∀ x, x ∈ K ↔ γ * x * γ⁻¹ ∈ K') :
    coinducedValue H N K →+ coinducedValue H N K' :=
  let c : G ⧸ K' → G ⧸ K := Quotient.map' (· * γ) fun a b hab => QuotientGroup.leftRel_apply.2 <|
    (hγ _).2 <| by
      simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
      exact QuotientGroup.leftRel_apply.1 hab
  have hq (g : G) (y : G ⧸ K') : c (g • y) = g • c y :=
    QuotientGroup.induction_on y fun a => congrArg QuotientGroup.mk (mul_assoc g a γ)
  { toFun := fun f => ⟨fun s => f.1 ⟨c s, MulAction.mem_fixedPoints.2
        fun m => (hq m s).symm.trans (congrArg _ (MulAction.mem_fixedPoints.1 s.2 m))⟩,
      fun n s _ hts => f.2 n _ _ ((congrArg c hts).trans (hq n s))⟩
    map_zero' := rfl
    map_add' _ _ := rfl }

/-- `ρ_H N`, the `G`-Mackey functor coinduced from the `W_G H`-module `N`: values
`coinducedValue`, restrictions `coinducedRes`, transfers `coinducedTr`, conjugations
`coinducedConj`. Double coset formula (Schwede's verification): for `s = bL`, the `H`-fixed `tK`
over `sJ` are the `blrK` (`r ∈ R`, `l(L ∩ ʳK) ∈ L/(L ∩ ʳK)`), each exactly once.
See more: Schwede, Global homotopy theory, proof of Theorem 3.4.22 (i), pp. 325–326.
Catalogue: ht-con-the-g-mackey-functor-rho-h-n-coinduced-from-a-weyl-group-mod. -/
def coinduced : MackeyFunctor G :=
  have key (γ a b : G) : γ * ((a * γ)⁻¹ * (b * γ)) * γ⁻¹ = a⁻¹ * b := by
    simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  have wd {γ : G} {K K' : Subgroup G} (hγ : ∀ x, x ∈ K ↔ γ * x * γ⁻¹ ∈ K') (a b : G) :
      (a * γ)⁻¹ * (b * γ) ∈ K ↔ a⁻¹ * b ∈ K' := by rw [hγ, key]
  have hfix {K : Subgroup G} (a : G) :
      (a : G ⧸ K) ∈ MulAction.fixedPoints H (G ⧸ K) ↔ ∀ m ∈ H, (m * a)⁻¹ * a ∈ K :=
    ⟨fun h m hm => QuotientGroup.eq.1 (MulAction.mem_fixedPoints.1 h ⟨m, hm⟩),
      fun h => MulAction.mem_fixedPoints.2 fun m => QuotientGroup.eq.2 (h m m.2)⟩
  have fixπ {L K : Subgroup G} (h : L ≤ K) (t : MulAction.fixedPoints H (G ⧸ L)) :
      Subgroup.quotientMapOfLE h t.1 ∈ MulAction.fixedPoints H (G ⧸ K) := by
    obtain ⟨t, ht⟩ := t
    induction t using QuotientGroup.induction_on with
    | H a => exact (hfix a).2 fun m hm => h ((hfix a).1 ht m hm)
  { obj := fun K => coinducedValue H N K
    addCommGroup := fun _ => inferInstance
    res := fun h => coinducedRes H N h
    tr := fun h => coinducedTr H N h
    conj := fun γ {_ _} hγ => coinducedConj H N γ hγ
    res_self := fun K => by
      ext f ⟨s, hs⟩
      induction s using QuotientGroup.induction_on with
      | H a => rfl
    tr_self := fun K => by
      have hq : ∀ y : G ⧸ K, Subgroup.quotientMapOfLE (le_refl K) y = y := fun y =>
        QuotientGroup.induction_on y fun _ => rfl
      ext f s
      change ∑ t ∈ (Set.toFinite _).toFinset, f.1 t = f.1 s
      rw [Finset.sum_eq_single s (fun t ht hts => absurd (Subtype.ext (by
          simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hq] at ht; exact ht)) hts)
        (fun hs => absurd (by simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hq]) hs)]
    conj_of_mem := fun {K} g hg _ => by
      ext f ⟨s, hs⟩
      induction s using QuotientGroup.induction_on with
      | H a => exact congrArg f.1 (Subtype.ext (QuotientGroup.mk_mul_of_mem a hg))
    res_res := fun _ _ => by
      ext f ⟨s, hs⟩
      induction s using QuotientGroup.induction_on with
      | H a => rfl
    tr_tr := fun {L K J} h₁ h₂ => by
      ext f ⟨s, hs⟩
      dsimp only [coinducedTr, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.comp_apply]
      rw [Finset.sum_comm' (t' := (Set.toFinite {t : MulAction.fixedPoints H (G ⧸ L) |
          Subgroup.quotientMapOfLE (h₁.trans h₂) t = s}).toFinset)
        (s' := fun t => {⟨Subgroup.quotientMapOfLE h₁ t.1, fixπ h₁ t⟩})]
      · exact Finset.sum_congr rfl fun t _ => Finset.sum_singleton _ _
      · rintro ⟨u, hu⟩ ⟨t, ht⟩
        have e : Subgroup.quotientMapOfLE h₂ (Subgroup.quotientMapOfLE h₁ t) =
            Subgroup.quotientMapOfLE (h₁.trans h₂) t := QuotientGroup.induction_on t fun _ => rfl
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton,
          Subtype.ext_iff]
        constructor
        · rintro ⟨ha, hb⟩
          exact ⟨hb.symm, by rw [← e, hb]; exact ha⟩
        · rintro ⟨ha, hb⟩
          exact ⟨by rw [ha, e]; exact hb, ha.symm⟩
    conj_conj := fun g g' {_ _ _} _ _ _ => by
      ext f ⟨s, hs⟩
      induction s using QuotientGroup.induction_on with
      | H a => exact congrArg f.1 (Subtype.ext (congrArg QuotientGroup.mk (mul_assoc a g g')))
    tr_conj := fun g {K J K' J'} hK hJ h h' => by
      ext f ⟨s, hs⟩
      induction s using QuotientGroup.induction_on with
      | H b =>
      dsimp only [coinducedTr, coinducedConj, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        AddMonoidHom.comp_apply]
      let c : G ⧸ K → G ⧸ K' := Quotient.map' (· * g) fun a a' haa =>
        QuotientGroup.leftRel_apply.2 ((wd hK a a').2 (QuotientGroup.leftRel_apply.1 haa))
      have fixc (t : MulAction.fixedPoints H (G ⧸ K)) :
          c t.1 ∈ MulAction.fixedPoints H (G ⧸ K') := by
        obtain ⟨t, ht⟩ := t
        induction t using QuotientGroup.induction_on with
        | H a =>
          refine (hfix (a * g)).2 fun m hm => ?_
          have := (wd hK _ _).2 ((hfix a).1 ht m hm)
          rwa [mul_assoc m a g] at this
      refine Finset.sum_bij (fun t _ => ⟨c t.1, fixc t⟩) ?_ ?_ ?_ fun _ _ => rfl
      · rintro ⟨t, ht⟩ hx
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx ⊢
        induction t using QuotientGroup.induction_on with
        | H a => exact QuotientGroup.eq.2 ((wd hJ a b).2 (QuotientGroup.eq.1 hx))
      · rintro ⟨t, ht⟩ - ⟨t', ht'⟩ - e
        induction t using QuotientGroup.induction_on with
        | H a =>
        induction t' using QuotientGroup.induction_on with
        | H a' =>
        exact Subtype.ext (QuotientGroup.eq.2
          ((wd hK a a').1 (QuotientGroup.eq.1 (congrArg Subtype.val e))))
      · rintro ⟨t, ht⟩ htm
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at htm
        induction t using QuotientGroup.induction_on with
        | H c' =>
        refine ⟨⟨((c' * g⁻¹ : G) : G ⧸ K), (hfix _).2 fun m hm => (wd hK _ _).1 ?_⟩, ?_, ?_⟩
        · rw [mul_assoc m, inv_mul_cancel_right]
          exact (hfix c').1 ht m hm
        · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          refine QuotientGroup.eq.2 ((wd hJ _ _).1 ?_)
          show (c' * g⁻¹ * g)⁻¹ * (b * g) ∈ J'
          rw [inv_mul_cancel_right]
          exact QuotientGroup.eq.1 htm
        · exact Subtype.ext (congrArg QuotientGroup.mk (inv_mul_cancel_right c' g))
    res_conj := fun _ {_ _ _ _} _ _ _ _ => by
      ext f ⟨s, hs⟩
      induction s using QuotientGroup.induction_on with
      | H a => rfl
    res_tr := fun {K L J} hK hL R hRJ hR A B hA hB => by
      ext f ⟨s, hs⟩
      induction s using QuotientGroup.induction_on with
      | H b =>
      rw [AddMonoidHom.finsetSum_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      dsimp only [coinducedTr, coinducedConj, coinducedRes, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        AddMonoidHom.comp_apply]
      rw [Finset.sum_sigma']
      symm
      let φ (r : G) : G ⧸ A r → G ⧸ K := Quotient.map' (· * r) fun a c hac =>
        QuotientGroup.leftRel_apply.2 <| by
          have := ((hA r _).1 (QuotientGroup.leftRel_apply.1 hac)).2
          simp only [mul_inv_rev, mul_assoc] at this ⊢
          exact this
      have fixφ (r : G) (u : MulAction.fixedPoints H (G ⧸ A r)) :
          φ r u.1 ∈ MulAction.fixedPoints H (G ⧸ K) := by
        obtain ⟨u, hu⟩ := u
        induction u using QuotientGroup.induction_on with
        | H a =>
          refine (hfix (a * r)).2 fun m hm => ?_
          have := ((hA r _).1 ((hfix a).1 hu m hm)).2
          simp only [mul_inv_rev, mul_assoc] at this ⊢
          exact this
      refine Finset.sum_bij (fun x _ => ⟨φ x.1 x.2.1, fixφ x.1 x.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨r, u, hu⟩ hx
        simp only [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx ⊢
        obtain ⟨hr, hx⟩ := hx
        induction u using QuotientGroup.induction_on with
        | H a =>
        change ((a * r : G) : G ⧸ J) = b
        change (a : G ⧸ L) = b at hx
        rw [QuotientGroup.eq] at hx ⊢
        rw [mul_inv_rev, mul_assoc]
        exact J.mul_mem (J.inv_mem (hRJ r hr)) (hL hx)
      · rintro ⟨r, u, hu⟩ hx ⟨r', u', hu'⟩ hx' e
        simp only [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hx hx'
        obtain ⟨hr, hx⟩ := hx
        obtain ⟨hr', hx'⟩ := hx'
        induction u using QuotientGroup.induction_on with
        | H a =>
        induction u' using QuotientGroup.induction_on with
        | H a' =>
        change (a : G ⧸ L) = b at hx
        change (a' : G ⧸ L) = b at hx'
        have e' : (a * r)⁻¹ * (a' * r') ∈ K := QuotientGroup.eq.1 (congrArg Subtype.val e)
        have hl : a⁻¹ * a' ∈ L := QuotientGroup.eq.1 (hx.trans hx'.symm)
        obtain ⟨ρ, -, huniq⟩ := hR r' (hRJ r' hr')
        have h₁ := huniq r' ⟨hr', 1, L.one_mem, 1, K.one_mem, by rw [one_mul, mul_one]⟩
        have h₂ := huniq r ⟨hr, (a⁻¹ * a')⁻¹, L.inv_mem hl, (a * r)⁻¹ * (a' * r'), e', by group⟩
        obtain rfl : r = r' := h₂.trans h₁.symm
        refine congrArg (Sigma.mk r) (Subtype.ext (QuotientGroup.eq.2 ((hA r _).2 ⟨hl, ?_⟩)))
        simp only [mul_inv_rev, mul_assoc] at e' ⊢
        exact e'
      · rintro ⟨t, ht⟩ htm
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at htm
        induction t using QuotientGroup.induction_on with
        | H c =>
        change (c : G ⧸ J) = b at htm
        obtain ⟨r, ⟨hr, l, hl, k, hk, e⟩, -⟩ := hR _ (QuotientGroup.eq.1 htm.symm)
        have hc : c = b * l * r * k := by rw [mul_assoc b l, mul_assoc b, ← e, mul_inv_cancel_left]
        refine ⟨⟨r, ((b * l : G) : G ⧸ A r), (hfix _).2 fun m hm => (hA r _).2 ⟨?_, ?_⟩⟩, ?_, ?_⟩
        · have e₂ : (m * (b * l))⁻¹ * (b * l) = l⁻¹ * ((m * b)⁻¹ * b) * l := by group
          rw [e₂]
          exact L.mul_mem (L.mul_mem (L.inv_mem hl) ((hfix b).1 hs m hm)) hl
        · have e₂ : r⁻¹ * ((m * (b * l))⁻¹ * (b * l)) * r = k * ((m * c)⁻¹ * c) * k⁻¹ := by
            rw [hc]; group
          rw [e₂]
          exact K.mul_mem (K.mul_mem hk ((hfix c).1 ht m hm)) (K.inv_mem hk)
        · simp only [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          exact ⟨hr, QuotientGroup.mk_mul_of_mem b hl⟩
        · refine Subtype.ext ?_
          change ((b * l * r : G) : G ⧸ K) = c
          rw [hc]
          exact (QuotientGroup.mk_mul_of_mem _ hk).symm
      · rintro ⟨r, u, hu⟩ -
        induction u using QuotientGroup.induction_on with
        | H a => rfl }

/-- `ρ_H φ : ρ_H N₁ → ρ_H N₂` for a `W_G H`-module map `φ : N₁ → N₂`: post-composition with `φ`.
See more: Schwede, Global homotopy theory, proof of Theorem 3.4.22 (i), pp. 325–326.
Catalogue: ht-con-the-g-mackey-functor-rho-h-n-coinduced-from-a-weyl-group-mod. -/
def coinducedMap {N₁ N₂ : Type u} [AddCommGroup N₁] [DistribMulAction W[H] N₁] [AddCommGroup N₂]
    [DistribMulAction W[H] N₂] (φ : N₁ →+[W[H]] N₂) :
    Hom (coinduced H N₁) (coinduced H N₂) where
  app K := ({
      toFun := fun f => ⟨fun s => φ (f.1 s), fun n s t hts =>
        (congrArg φ (f.2 n s t hts)).trans (map_smul φ _ _)⟩
      map_zero' := Subtype.ext (funext fun _ => map_zero φ)
      map_add' _ _ := Subtype.ext (funext fun _ => map_add φ _ _) } :
    coinducedValue H N₁ K →+ coinducedValue H N₂ K)
  app_res _ := AddMonoidHom.ext fun _ => rfl
  app_tr _ := AddMonoidHom.ext fun f => Subtype.ext (funext fun _ => map_sum φ (fun t => f.1 t) _)
  app_conj _ {_ _} _ := AddMonoidHom.ext fun _ => rfl

end MackeyFunctor
