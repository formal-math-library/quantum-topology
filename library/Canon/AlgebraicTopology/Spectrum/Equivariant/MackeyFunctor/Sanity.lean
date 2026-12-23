import Canon.AlgebraicTopology.Spectrum.Equivariant.MackeyFunctor
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.GroupTheory.Index

open CategoryTheory MackeyFunctor

noncomputable section

namespace MackeyFunctor.Sanity

local notation "W[" H "]" =>
  Subgroup.normalizer (H : Set _) ⧸ Subgroup.subgroupOf H (Subgroup.normalizer (H : Set _))

/-- The cyclic group of order two. -/
abbrev C₂ := Multiplicative (ZMod 2)

/-- The trivial group's Mackey functor with value `ℤ` and all structure maps the identity. -/
def trivialGroupZ : MackeyFunctor.{0} Unit where
  obj _ := ℤ
  addCommGroup _ := inferInstanceAs (AddCommGroup ℤ)
  res _ := AddMonoidHom.id ℤ
  tr _ := AddMonoidHom.id ℤ
  conj := fun _ {_ _} _ => AddMonoidHom.id ℤ
  res_self _ := rfl
  tr_self _ := rfl
  conj_of_mem _ _ _ := rfl
  res_res _ _ := rfl
  tr_tr _ _ := rfl
  conj_conj := fun _ _ {_ _ _} _ _ _ => rfl
  tr_conj := fun _ {_ _ _ _} _ _ _ _ => rfl
  res_conj := fun _ {_ _ _ _} _ _ _ _ => rfl
  res_tr _ _ R _ hR _ _ _ _ := by
    obtain ⟨r, ⟨hr, -⟩, -⟩ := hR 1 (Subgroup.one_mem _)
    rw [Finset.eq_singleton_iff_unique_mem.2 ⟨hr, fun _ _ => Subsingleton.elim _ _⟩,
      Finset.sum_singleton]
    rfl

/-- The identity morphism of `trivialGroupZ`. -/
def idTrivialGroupZ : MackeyFunctor.Hom trivialGroupZ trivialGroupZ := 𝟙 trivialGroupZ

/-- `trivialGroupZ` with the ring structure of `ℤ` on its single value. -/
def trivialGroupZGreen : GreenFunctor.{0} Unit :=
  { toMackeyFunctor := trivialGroupZ
    mul := fun _ => (AddMonoidHom.mul : ℤ →+ ℤ →+ ℤ)
    one := fun _ => (1 : ℤ)
    mul_assoc := fun _ (x y z : ℤ) => _root_.mul_assoc x y z
    mul_comm := fun _ (x y : ℤ) => _root_.mul_comm x y
    one_mul := fun _ (x : ℤ) => _root_.one_mul x
    res_mul := fun _ _ _ => rfl
    res_one := fun _ => rfl
    conj_mul := fun _ {_ _} _ _ _ => rfl
    conj_one := fun _ {_ _} _ => rfl
    tr_mul_res := fun _ _ _ => rfl }

/-- The trivial action of `W_{C₂}(e)` on `ℤ`. -/
@[instance_reducible]
def trivialAction : DistribMulAction W[(⊥ : Subgroup C₂)] ℤ :=
  DistribMulAction.compHom ℤ (1 : W[(⊥ : Subgroup C₂)] →* ℤˣ)

attribute [local instance] trivialAction

/-- The point `gH` of `(G/H)^H` for `H = e`. -/
def botPt {G : Type*} [Group G] (g : G) :
    MulAction.fixedPoints (⊥ : Subgroup G) (G ⧸ (⊥ : Subgroup G)) :=
  ⟨g, MulAction.mem_fixedPoints.2 fun m => by
    obtain ⟨m, hm⟩ := m
    rw [Subgroup.mem_bot] at hm
    subst hm
    exact one_smul G (g : G ⧸ (⊥ : Subgroup G))⟩

/-- The point `eH` of `(G/H)^H`. -/
def basePt {G : Type*} [Group G] (H : Subgroup G) : MulAction.fixedPoints H (G ⧸ H) :=
  ⟨((1 : G) : G ⧸ H), MulAction.mem_fixedPoints.2 fun m => by
    change (((m : G) * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
    rw [mul_one, QuotientGroup.eq, mul_one]
    exact H.inv_mem m.2⟩

/-- The point `C₂/C₂` of `(C₂/C₂)^e`. -/
def topPt : MulAction.fixedPoints (⊥ : Subgroup C₂) (C₂ ⧸ (⊤ : Subgroup C₂)) :=
  ⟨((1 : C₂) : C₂ ⧸ ⊤), MulAction.mem_fixedPoints.2 fun _ =>
    QuotientGroup.subsingleton_quotient_top.elim _ _⟩

/-- The sign character of `C₂`. -/
def signC₂ : C₂ →* ℤˣ where
  toFun x := if x = 1 then 1 else -1
  map_one' := rfl
  map_mul' := by decide

/-- The sign of `C₂` on `W_{C₂}(e) = N_{C₂}(e)/e`. -/
def signW : W[(⊥ : Subgroup C₂)] →* ℤˣ :=
  QuotientGroup.lift _ (signC₂.comp (Subgroup.normalizer ((⊥ : Subgroup C₂) : Set C₂)).subtype)
    fun n hn => by
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_bot] at hn
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, hn, map_one]

/-- `ℤ` with `W_{C₂}(e) ≅ C₂` acting by the sign. -/
def SignZ : Type := ℤ

instance : AddCommGroup SignZ := inferInstanceAs (AddCommGroup ℤ)

instance : DistribMulAction W[(⊥ : Subgroup C₂)] SignZ :=
  letI : DistribMulAction ℤˣ SignZ := inferInstanceAs (DistribMulAction ℤˣ ℤ)
  DistribMulAction.compHom SignZ signW

/-- Multiplication by `2`, a map of `W_{C₂}(e)`-modules `ℤ → ℤ` (trivial action). -/
def twiceW : ℤ →+[W[(⊥ : Subgroup C₂)]] ℤ where
  toFun x := 2 * x
  map_smul' w x := by
    change 2 * ((1 : ℤˣ) • x) = (1 : ℤˣ) • (2 * x)
    rw [one_smul, one_smul]
  map_zero' := mul_zero 2
  map_add' := mul_add 2

/-- The constant function `1` is `W_{C₂}(e)`-equivariant for the trivial action. -/
theorem const_one_mem (K : Subgroup C₂) :
    (fun _ => (1 : ℤ)) ∈ coinducedValue (⊥ : Subgroup C₂) ℤ K :=
  fun _ _ _ _ => (one_smul ℤˣ (1 : ℤ)).symm

/-- The constant element `1` of `(ρ_e ℤ)(K)`. -/
def constOne (K : Subgroup C₂) : coinducedValue (⊥ : Subgroup C₂) ℤ K := ⟨_, const_one_mem K⟩

/-- Every coset of `G ⧸ K` is fixed by the trivial subgroup. -/
theorem bot_fixed {G : Type*} [Group G] {K : Subgroup G} (x : G ⧸ K) :
    x ∈ MulAction.fixedPoints (⊥ : Subgroup G) (G ⧸ K) :=
  MulAction.mem_fixedPoints.2 fun m => by
    obtain ⟨m, hm⟩ := m
    rw [Subgroup.mem_bot] at hm
    subst hm
    exact one_smul G x

/-- Conjugation preserves the trivial subgroup. -/
theorem mem_bot_conj {G : Type*} [Group G] (g : G) :
    ∀ x, x ∈ (⊥ : Subgroup G) ↔ g * x * g⁻¹ ∈ (⊥ : Subgroup G) := fun x => by
  rw [Subgroup.mem_bot, Subgroup.mem_bot, conj_eq_one_iff]

/-- Every element normalises the trivial subgroup. -/
theorem mem_normalizer_bot {G : Type*} [Group G] (g : G) :
    g ∈ Subgroup.normalizer ((⊥ : Subgroup G) : Set G) :=
  Subgroup.mem_normalizer_iff.2 (mem_bot_conj g)

/-- `|C₂| = 2`. -/
theorem card_C₂ : Nat.card C₂ = 2 := by
  rw [Nat.card_eq_fintype_card]
  rfl

/-- A proper subgroup of `C₂` has index `2`. -/
theorem relIndex_top_of_lt {K : Subgroup C₂} (hK : K < ⊤) : K.relIndex ⊤ = 2 := by
  rw [Subgroup.relIndex_top_right]
  have hd : K.index ∣ 2 := by
    have := K.index_dvd_card
    rwa [card_C₂] at this
  rcases (Nat.dvd_prime Nat.prime_two).1 hd with h1 | h1
  · exact absurd (Subgroup.index_eq_one.1 h1) hK.ne
  · exact h1

open MulAction in
/-- A subgroup acts on `G ⧸ K` through left multiplication. -/
theorem smul_coe {G : Type*} [Group G] {S K : Subgroup G} (s : S) (a : G) :
    s • (a : G ⧸ K) = ((s * a : G) : G ⧸ K) :=
  rfl

open MulAction in
/-- Conjugate pairs of subgroups have the same relative index. -/
theorem relIndex_conj {G : Type*} [Group G]
    (g : G) {K H K' H' : Subgroup G} (hK : ∀ x, x ∈ K' ↔ g * x * g⁻¹ ∈ K)
    (hH : ∀ x, x ∈ H' ↔ g * x * g⁻¹ ∈ H) : K'.relIndex H' = K.relIndex H := by
  have eK : K' = K.comap (MulAut.conj g).toMonoidHom := by ext; simp [hK]
  have eH : H' = H.comap (MulAut.conj g).toMonoidHom := by ext; simp [hH]
  rw [eK, eH, Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective
    (MulAut.conj g).surjective]

open MulAction in
/-- The stabilizer of `rK ∈ G ⧸ K` in `L` is `L ∩ rKr⁻¹`, as a subgroup of `L`. -/
theorem stabilizer_coe_eq {G : Type*} [Group G] {K L A : Subgroup G} (r : G)
    (hA : ∀ x, x ∈ A ↔ x ∈ L ∧ r⁻¹ * x * r ∈ K) :
    stabilizer L ((r : G) : G ⧸ K) = A.subgroupOf L := by
  ext l
  rw [mem_stabilizer_iff, Subgroup.mem_subgroupOf, hA, smul_coe,
    eq_comm, QuotientGroup.eq]
  simp [l.2, mul_assoc]

open MulAction in
/-- `[L : L ∩ rKr⁻¹]` is the size of the `L`-orbit of `rK`. -/
theorem relIndex_eq_ncard_orbit {G : Type*} [Group G] {K L A : Subgroup G} (r : G)
    (hA : ∀ x, x ∈ A ↔ x ∈ L ∧ r⁻¹ * x * r ∈ K) :
    A.relIndex L = (orbit L ((r : G) : G ⧸ K)).ncard := by
  rw [Subgroup.relIndex, ← stabilizer_coe_eq r hA, index_stabilizer]

open MulAction in
/-- The `H`-orbit of the base point of `G ⧸ K` is the disjoint union of the `L`-orbits of the
cosets `rK`, `r` running over a system of representatives of `L\H/K`. -/
theorem orbit_eq_biUnion {G : Type*} [Group G] {K L H : Subgroup G} (hL : L ≤ H) (R : Finset G)
    (hRH : ∀ r ∈ R, r ∈ H) (hR : ∀ h ∈ H, ∃! r, r ∈ R ∧ ∃ l ∈ L, ∃ k ∈ K, h = l * r * k) :
    orbit H ((1 : G) : G ⧸ K) = ⋃ r ∈ (R : Set G), orbit L ((r : G) : G ⧸ K) := by
  ext x
  simp only [mem_orbit_iff, Set.mem_iUnion, Finset.mem_coe, smul_coe,
    mul_one, Subtype.exists, exists_prop]
  constructor
  · rintro ⟨h, hH, rfl⟩
    obtain ⟨r, ⟨hr, l, hl, k, hk, rfl⟩, -⟩ := hR h hH
    refine ⟨r, hr, l, hl, ?_⟩
    rw [QuotientGroup.eq]
    simpa [mul_assoc] using hk
  · rintro ⟨r, hr, l, hl, rfl⟩
    exact ⟨l * r, H.mul_mem (hL hl) (hRH r hr), rfl⟩

open MulAction in
/-- Distinct representatives of `L\H/K` have disjoint `L`-orbits in `G ⧸ K`. -/
theorem pairwiseDisjoint_orbit {G : Type*} [Group G]
    {K L H : Subgroup G} (R : Finset G) (hRH : ∀ r ∈ R, r ∈ H)
    (hR : ∀ h ∈ H, ∃! r, r ∈ R ∧ ∃ l ∈ L, ∃ k ∈ K, h = l * r * k) :
    (R : Set G).PairwiseDisjoint fun r => orbit L ((r : G) : G ⧸ K) := by
  intro r hr r' hr' hne
  refine Set.disjoint_left.2 fun x hx hx' => hne ?_
  obtain ⟨l, rfl⟩ := mem_orbit_iff.1 hx
  obtain ⟨l', hl'⟩ := mem_orbit_iff.1 hx'
  rw [smul_coe, smul_coe, QuotientGroup.eq] at hl'
  obtain ⟨r₀, -, huniq⟩ := hR r' (hRH r' hr')
  have h₁ := huniq r' ⟨hr', 1, L.one_mem, 1, K.one_mem, by simp⟩
  have h₂ := huniq r ⟨hr, (l' : G)⁻¹ * l, L.mul_mem (L.inv_mem l'.2) l.2,
    ((l : G) * r)⁻¹ * ((l' : G) * r'), by simpa using K.inv_mem hl', by group⟩
  exact h₂.trans h₁.symm

open MulAction in
/-- The double coset count `[H : K] = Σ_{r ∈ R} [L : L ∩ rKr⁻¹]`. -/
theorem relIndex_eq_sum {G : Type*} [Group G] [Finite G]
    {K L H : Subgroup G} (hL : L ≤ H) (R : Finset G)
    (hRH : ∀ r ∈ R, r ∈ H) (hR : ∀ h ∈ H, ∃! r, r ∈ R ∧ ∃ l ∈ L, ∃ k ∈ K, h = l * r * k)
    (A : G → Subgroup G) (hA : ∀ r x, x ∈ A r ↔ x ∈ L ∧ r⁻¹ * x * r ∈ K) :
    K.relIndex H = ∑ r ∈ R, (A r).relIndex L := by
  have hstab : stabilizer H ((1 : G) : G ⧸ K) = K.subgroupOf H := by
    ext h
    rw [mem_stabilizer_iff, Subgroup.mem_subgroupOf, smul_coe,
      mul_one, QuotientGroup.eq]
    simp
  rw [Subgroup.relIndex, ← hstab, index_stabilizer, orbit_eq_biUnion hL R hRH hR,
    Set.Finite.ncard_biUnion R.finite_toSet (fun _ _ => Set.toFinite _)
      (pairwiseDisjoint_orbit R hRH hR), finsum_mem_coe_finset]
  exact Finset.sum_congr rfl fun r _ => (relIndex_eq_ncard_orbit r (hA r)).symm

/-- The constant `G`-Mackey functor `ℤ` (restated from the inhabitant witness): `res` and `g⋆` the
identity, `tr^H_K = [H : K] · -`. -/
def constantZ (G : Type*) [Group G] [Finite G] : MackeyFunctor.{0} G where
  obj _ := ℤ
  addCommGroup _ := inferInstanceAs (AddCommGroup ℤ)
  res _ := AddMonoidHom.id ℤ
  tr {K H} _ := AddMonoidHom.mulLeft (K.relIndex H : ℤ)
  conj := fun _ {_ _} _ => AddMonoidHom.id ℤ
  res_self _ := rfl
  tr_self H := AddMonoidHom.ext fun x => by
    simp [Subgroup.relIndex_self]
  conj_of_mem _ _ _ := rfl
  res_res _ _ := rfl
  tr_tr {L K H} h₁ h₂ := AddMonoidHom.ext fun x => by
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft,
      ← Subgroup.relIndex_mul_relIndex L K H h₁ h₂, Nat.cast_mul]
    ring
  conj_conj := fun _ _ {_ _ _} _ _ _ => rfl
  tr_conj g {K H K' H'} hK hH _ _ := AddMonoidHom.ext fun x => by
    simp [relIndex_conj g hK hH]
  res_conj := fun _ {_ _ _ _} _ _ _ _ => rfl
  res_tr {K L H} hK hL R hRH hR A B hA hB := AddMonoidHom.ext fun x => by
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.finsetSum_apply, AddMonoidHom.id_apply,
      AddMonoidHom.coe_mulLeft, ← Finset.sum_mul, relIndex_eq_sum hL R hRH hR A hA,
      Nat.cast_sum]

/-- The constant `C₂`-Mackey functor `ℤ`. -/
def constantZC₂ : MackeyFunctor.{0} C₂ := constantZ C₂

/-- Test (constant Mackey functor `ℤ` on `C₂`): `M(e) = M(C₂) = ℤ`, `res^{C₂}_e = id` and
`tr^{C₂}_e` is multiplication by `[C₂ : e] = 2`. -/
theorem constantZC₂_res_tr (x : ℤ) :
    constantZC₂.res (bot_le : (⊥ : Subgroup C₂) ≤ ⊤) x = x ∧
      constantZC₂.tr (bot_le : (⊥ : Subgroup C₂) ≤ ⊤) x = 2 * x := by
  refine ⟨rfl, ?_⟩
  change ((⊥ : Subgroup C₂).relIndex ⊤ : ℤ) * x = 2 * x
  rw [relIndex_top_of_lt bot_lt_top, Nat.cast_ofNat]

/-- The double coset formula for `K = L = e`, `H = G`: `res^G_e ∘ tr^G_e = Σ_{g ∈ G} g⋆`. -/
theorem res_tr_bot {G : Type*} [Group G] [Fintype G] (M : MackeyFunctor.{0} G)
    (x : M.obj ⊥) :
    M.res (le_top : (⊥ : Subgroup G) ≤ ⊤) (M.tr (le_top : (⊥ : Subgroup G) ≤ ⊤) x) =
      ∑ g : G, M.conj g (K := ⊥) (H := ⊥) (fun y => by simp) x := by
  have e := M.res_tr (K := ⊥) (L := ⊥) (H := ⊤) le_top le_top Finset.univ
    (fun r _ => Subgroup.mem_top r)
    (fun h _ => ⟨h, ⟨Finset.mem_univ h, 1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp⟩,
      fun r ⟨_, l, hl, k, hk, e⟩ => by
        rw [Subgroup.mem_bot] at hl hk
        subst hl hk
        simp [e]⟩)
    (fun _ => ⊥) (fun _ => ⊥)
    (fun r y => by simp only [Subgroup.mem_bot]; exact ⟨fun h => ⟨h, by simp [h]⟩, And.left⟩)
    (fun r y => by simp only [Subgroup.mem_bot]; exact ⟨fun h => ⟨by simp [h], h⟩, And.right⟩)
  simp only [M.tr_self, M.res_self, AddMonoidHom.id_comp, AddMonoidHom.comp_id] at e
  have := DFunLike.congr_fun e x
  simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply] at this
  exact this

/-- A morphism of Mackey functors commutes with `res^H_K ∘ tr^H_K`. -/
theorem hom_app_res_tr {G : Type*} [Group G] [Finite G] {M N : MackeyFunctor.{0} G}
    (f : M.Hom N) {K H : Subgroup G} (h : K ≤ H) (x : M.obj K) :
    f.app K (M.res h (M.tr h x)) = N.res h (N.tr h (f.app K x)) := by
  have e1 := DFunLike.congr_fun (f.app_res h) (M.tr h x)
  have e2 := DFunLike.congr_fun (f.app_tr h) x
  simp only [AddMonoidHom.comp_apply] at e1 e2
  rw [e1, e2]

/-- An isomorphism in `G-Mack` is bijective at every subgroup. -/
theorem iso_app_bijective {G : Type*} [Group G] [Finite G] {M N : MackeyFunctor.{0} G}
    (e : M ≅ N) (H : Subgroup G) : Function.Bijective (Hom.app e.hom H) := by
  have h1 : ∀ x, Hom.app e.inv H (Hom.app e.hom H x) = x := fun x =>
    DFunLike.congr_fun (congrArg (fun φ : M ⟶ M => Hom.app φ H) e.hom_inv_id) x
  have h2 : ∀ y, Hom.app e.hom H (Hom.app e.inv H y) = y := fun y =>
    DFunLike.congr_fun (congrArg (fun φ : N ⟶ N => Hom.app φ H) e.inv_hom_id) y
  exact ⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective h2⟩

/-- In a Green functor, `tr^H_K ∘ res^H_K` is multiplication by `tr^H_K(1)`. -/
theorem green_tr_res {G : Type*} [Group G] [Finite G] (R : GreenFunctor.{0} G)
    {K H : Subgroup G} (h : K ≤ H) (y : R.obj H) :
    R.tr h (R.res h y) = R.mul H (R.tr h (R.one K)) y := by
  have e := R.tr_mul_res h (R.one K) y
  rwa [R.one_mul] at e

/-- Frobenius reciprocity on the other side: `tr(res y · x) = y · tr x`. -/
theorem green_tr_res_mul {G : Type*} [Group G] [Finite G] (R : GreenFunctor.{0} G)
    {K H : Subgroup G} (h : K ≤ H) (x : R.obj K) (y : R.obj H) :
    R.tr h (R.mul K (R.res h y) x) = R.mul H y (R.tr h x) := by
  rw [R.mul_comm K (R.res h y) x, R.tr_mul_res, R.mul_comm H]

/-- Transfers from proper subgroups of `H` lie in `t_H M` (their classes in `τ_H M` vanish). -/
theorem tr_mem_transferSubgroup {G : Type*} [Group G] [Finite G] (M : MackeyFunctor.{0} G)
    {K H : Subgroup G} (h : K < H) (x : M.obj K) : M.tr h.le x ∈ M.transferSubgroup H :=
  AddSubgroup.mem_iSup_of_mem K (AddSubgroup.mem_iSup_of_mem h ⟨x, rfl⟩)

/-- For the constant `ℤ` on `C₂`, `t_{C₂} = 2ℤ`: the class of `2` in `τ_{C₂}` is `0` and
the class of `1` is not. -/
theorem constantZC₂_weylQuotient_top :
    (QuotientAddGroup.mk (2 : ℤ) : constantZC₂.weylQuotient ⊤) = 0 ∧
      (QuotientAddGroup.mk (1 : ℤ) : constantZC₂.weylQuotient ⊤) ≠ 0 := by
  have htr (K : Subgroup C₂) (hK : K < ⊤) (x : ℤ) : constantZC₂.tr hK.le x = 2 * x := by
    change ((K.relIndex ⊤ : ℕ) : ℤ) * x = 2 * x
    rw [relIndex_top_of_lt hK, Nat.cast_ofNat]
  have hle : constantZC₂.transferSubgroup ⊤ ≤ (AddSubgroup.zmultiples (2 : ℤ) : AddSubgroup ℤ) :=
    iSup₂_le fun K hK => by
      rintro _ ⟨x, rfl⟩
      exact Int.mem_zmultiples_iff.2 ⟨x, htr K hK x⟩
  refine ⟨(QuotientAddGroup.eq_zero_iff _).2 ?_, fun h => ?_⟩
  · have := tr_mem_transferSubgroup constantZC₂ (bot_lt_top : (⊥ : Subgroup C₂) < ⊤) (1 : ℤ)
    rw [htr ⊥ bot_lt_top 1] at this
    exact this
  · exact absurd (Int.mem_zmultiples_iff.1 (hle ((QuotientAddGroup.eq_zero_iff _).1 h)))
      (by decide)

/-- `t_e M = 0`: the trivial subgroup has no proper subgroups. -/
theorem transferSubgroup_bot {G : Type*} [Group G] [Finite G] (M : MackeyFunctor.{0} G) :
    M.transferSubgroup ⊥ = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun _ hK => absurd hK not_lt_bot)

/-- `t_e` of `trivialGroupZ` is zero. -/
theorem trivialGroupZ_transferSubgroup_bot : trivialGroupZ.transferSubgroup ⊥ = ⊥ :=
  transferSubgroup_bot _

/-- `ψ̄(5)` has nonzero component `5 ∈ τ_e = ℤ` for `trivialGroupZ`. -/
theorem comparison_trivialGroupZ_ne_zero : trivialGroupZ.comparison (5 : ℤ) ⊥ ≠ 0 := by
  intro h
  change (QuotientAddGroup.mk (trivialGroupZ.res le_top (5 : ℤ)) :
    trivialGroupZ.weylQuotient ⊥) = 0 at h
  have h' := (QuotientAddGroup.eq_zero_iff _).1 h
  rw [transferSubgroup_bot] at h'
  exact (by norm_num : (5 : ℤ) ≠ 0) (AddSubgroup.mem_bot.1 h')

/-- Conjugation by an element of `H` induces the identity of `τ_H M`. -/
theorem weylQuotientConj_of_mem {G : Type*} [Group G] [Finite G] (M : MackeyFunctor.{0} G)
    {H : Subgroup G} (g : G) (hg : g ∈ H) (h : ∀ x, x ∈ H ↔ g * x * g⁻¹ ∈ H) :
    M.weylQuotientConj g h = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun q => QuotientAddGroup.induction_on q fun x => by
    show (QuotientAddGroup.mk (M.conj g h x) : M.weylQuotient H) = QuotientAddGroup.mk x
    rw [M.conj_of_mem g hg h, AddMonoidHom.id_apply]

/-- For `trivialGroupZ`, `1⋆` fixes the nonzero class `ψ̄(5)_e`. -/
theorem weylQuotientConj_trivialGroupZ (h : ∀ x, x ∈ (⊥ : Subgroup Unit) ↔ 1 * x * 1⁻¹ ∈ ⊥) :
    trivialGroupZ.weylQuotientConj 1 h (trivialGroupZ.comparison (5 : ℤ) ⊥) =
      trivialGroupZ.comparison (5 : ℤ) ⊥ := by
  rw [weylQuotientConj_of_mem _ 1 (Subgroup.one_mem _) h, AddMonoidHom.id_apply]

/-- `ψ̄(5)` is a `G`-invariant tuple for `trivialGroupZ`. -/
theorem comparison_mem_invariantTuples :
    trivialGroupZ.comparison (5 : ℤ) ∈ trivialGroupZ.invariantTuples :=
  (trivialGroupZ.comparisonInvariant (5 : ℤ)).2

/-- `ψ(5)` has nonzero `e`-component for `trivialGroupZ`. -/
theorem comparisonInvariant_trivialGroupZ_ne_zero :
    (trivialGroupZ.comparisonInvariant (5 : ℤ)).1 ⊥ ≠ 0 :=
  comparison_trivialGroupZ_ne_zero

/-- `ψ` is Mathlib's corestriction of `ψ̄` (at `5` for `trivialGroupZ`). -/
theorem comparisonInvariant_eq_codRestrict :
    trivialGroupZ.comparisonInvariant (5 : ℤ) = AddMonoidHom.codRestrict trivialGroupZ.comparison
      trivialGroupZ.invariantTuples (fun y => (trivialGroupZ.comparisonInvariant y).2) (5 : ℤ) :=
  rfl

/-- `ψ̄` is Mathlib's `AddMonoidHom.pi` of the components `M(G) → M(H) → τ_H M`. -/
theorem comparison_eq_pi : trivialGroupZ.comparison =
    AddMonoidHom.pi fun _ => (QuotientAddGroup.mk' _).comp (trivialGroupZ.res le_top) :=
  rfl

/-- The descended conjugation is Mathlib's `QuotientAddGroup.map` of `g⋆`. -/
theorem weylQuotientConj_eq_map (h : ∀ x, x ∈ (⊥ : Subgroup Unit) ↔ 1 * x * 1⁻¹ ∈ ⊥)
    (hle : trivialGroupZ.transferSubgroup ⊥ ≤
      (trivialGroupZ.transferSubgroup ⊥).comap (trivialGroupZ.conj 1 h)) :
    trivialGroupZ.weylQuotientConj 1 h = QuotientAddGroup.map _ _ (trivialGroupZ.conj 1 h) hle :=
  rfl

/-- `(ρ_H N)(K) = 0` when `H` is not subconjugate to `K` (`H = C₂`, `K = e`). -/
theorem coinducedValue_top_bot (N : Type*) [AddCommGroup N]
    [DistribMulAction W[(⊤ : Subgroup C₂)] N] : coinducedValue (⊤ : Subgroup C₂) N ⊥ = ⊥ := by
  have : IsEmpty (MulAction.fixedPoints (⊤ : Subgroup C₂) (C₂ ⧸ (⊥ : Subgroup C₂))) := by
    refine ⟨fun ⟨s, hs⟩ => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective s
    have h := MulAction.mem_fixedPoints.1 hs ⟨Multiplicative.ofAdd 1, Subgroup.mem_top _⟩
    change ((Multiplicative.ofAdd (1 : ZMod 2) * x : C₂) : C₂ ⧸ (⊥ : Subgroup C₂)) = x at h
    rw [QuotientGroup.eq, Subgroup.mem_bot] at h
    clear hs
    revert h x
    decide
  exact eq_bot_iff.2 fun f _ => AddSubgroup.mem_bot.2 (Subsingleton.elim _ _)

/-- `(ρ_e N)(e) ≅ N` via `f ↦ f(e)`: every `f` satisfies `f(y) = [y] • f(e)`. -/
theorem coinducedValue_bot_apply {G : Type*} [Group G] [Finite G] (N : Type*) [AddCommGroup N]
    [DistribMulAction W[(⊥ : Subgroup G)] N] (f : coinducedValue (⊥ : Subgroup G) N ⊥)
    (y : Subgroup.normalizer ((⊥ : Subgroup G) : Set G)) :
    f.1 (botPt (y : G)) = (QuotientGroup.mk y : W[(⊥ : Subgroup G)]) • f.1 (botPt 1) :=
  f.2 y _ _ (congrArg (fun a : G => (a : G ⧸ (⊥ : Subgroup G))) (mul_one (y : G)).symm)

/-- A nonzero element: the constant map `1` lies in `(ρ_e ℤ)(e)` (trivial action). -/
theorem coinducedValue_const_one :
    (fun _ => (1 : ℤ)) ∈ coinducedValue (⊥ : Subgroup C₂) ℤ ⊥ :=
  const_one_mem ⊥

/-- `res^{C₂}_e` of the constant map `1` is the constant map `1`. -/
theorem coinducedRes_constOne (s : MulAction.fixedPoints (⊥ : Subgroup C₂) (C₂ ⧸ ⊥)) :
    (coinducedRes (⊥ : Subgroup C₂) ℤ (bot_le : (⊥ : Subgroup C₂) ≤ ⊤) (constOne ⊤)).1 s = 1 :=
  rfl

/-- `tr^K_K = id` for `ρ_H N`: the fibres of `(G/K)^H → (G/K)^H` are singletons. -/
theorem coinducedTr_self {G : Type*} [Group G] [Finite G] (H : Subgroup G) (N : Type*)
    [AddCommGroup N] [DistribMulAction W[H] N] (K : Subgroup G) (f : coinducedValue H N K) :
    coinducedTr H N (le_refl K) f = f := by
  have hq : ∀ y : G ⧸ K, Subgroup.quotientMapOfLE (le_refl K) y = y := fun y =>
    QuotientGroup.induction_on y fun _ => rfl
  ext s
  change ∑ t ∈ (Set.toFinite _).toFinset, f.1 t = f.1 s
  rw [Finset.sum_eq_single s (fun t ht hts => absurd (Subtype.ext (by simpa [hq] using ht)) hts)
    (fun hs => absurd (by simp [hq]) hs)]

/-- `tr^e_e` of the constant map `1` in `(ρ_e ℤ)(e)` is `1`. -/
theorem coinducedTr_constOne (s : MulAction.fixedPoints (⊥ : Subgroup C₂) (C₂ ⧸ ⊥)) :
    (coinducedTr (⊥ : Subgroup C₂) ℤ (le_refl ⊥) (constOne ⊥)).1 s = 1 := by
  rw [coinducedTr_self]
  rfl

/-- `(ρ_H N)(H) ≅ N` via `f ↦ f(eH)`, for every `H ≤ G` and `W_G H`-module `N`. -/
theorem coinducedValue_self_bijective {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (N : Type*) [AddCommGroup N] [DistribMulAction W[H] N] :
    Function.Bijective fun f : coinducedValue H N H => f.1 (basePt H) := by
  have hN : ∀ t : MulAction.fixedPoints H (G ⧸ H), ∃ n : Subgroup.normalizer (H : Set G),
      (t : G ⧸ H) = (n : G) • (basePt H : G ⧸ H) := by
    rintro ⟨t, ht⟩
    induction t using QuotientGroup.induction_on with
    | H g =>
    have h1 : ∀ h ∈ H, g⁻¹ * h * g ∈ H := fun h hh => by
      have := QuotientGroup.eq.1 (MulAction.mem_fixedPoints.1 ht ⟨h⁻¹, H.inv_mem hh⟩)
      simpa [mul_assoc] using this
    have hg : g ∈ Subgroup.normalizer (H : Set G) := by
      rw [Subgroup.mem_normalizer_iff'']
      intro h
      refine ⟨h1 h, fun hh => ?_⟩
      have hinj : Function.Injective fun x : H => (⟨g⁻¹ * x * g, h1 x x.2⟩ : H) :=
        fun x y e => Subtype.ext (by simpa using congrArg Subtype.val e)
      obtain ⟨x, hx⟩ := Finite.injective_iff_surjective.1 hinj ⟨_, hh⟩
      have := congrArg Subtype.val hx
      simp only [mul_left_inj, mul_right_inj] at this
      exact this ▸ x.2
    exact ⟨⟨g, hg⟩, by
      change (g : G ⧸ H) = ((g * 1 : G) : G ⧸ H)
      rw [mul_one]⟩
  choose n hn using hN
  refine ⟨fun f f' e => Subtype.ext (funext fun t => ?_), fun x => ?_⟩
  · rw [f.2 (n t) (basePt H) t (hn t), f'.2 (n t) (basePt H) t (hn t)]
    exact congrArg _ e
  · refine ⟨⟨fun t => (QuotientGroup.mk (n t) : W[H]) • x, fun m s t hts => ?_⟩, ?_⟩
    · have e : (n t : G) • (basePt H : G ⧸ H) = ((m : G) * n s) • (basePt H : G ⧸ H) := by
        rw [← hn t, hts, hn s, mul_smul]
      change ((n t * 1 : G) : G ⧸ H) = ((m * n s * 1 : G) : G ⧸ H) at e
      rw [mul_one, mul_one, QuotientGroup.eq] at e
      have hW : (QuotientGroup.mk (n t) : W[H]) = QuotientGroup.mk (m * n s) := by
        rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
        simpa using e
      change (QuotientGroup.mk (n t) : W[H]) • x =
        (QuotientGroup.mk m : W[H]) • (QuotientGroup.mk (n s) : W[H]) • x
      rw [hW, QuotientGroup.mk_mul, mul_smul]
    · change (QuotientGroup.mk (n (basePt H)) : W[H]) • x = x
      have h1 : (QuotientGroup.mk (n (basePt H)) : W[H]) = 1 := by
        rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
        have := QuotientGroup.eq.1 (hn (basePt H))
        simpa using this
      rw [h1, one_smul]

/-- In `ρ_e ℤ` on `C₂` (the constant Mackey functor `ℤ`), `tr^{C₂}_e 1 = 2`. -/
theorem coinduced_tr_constOne :
    ((coinduced (⊥ : Subgroup C₂) ℤ).tr (bot_le : (⊥ : Subgroup C₂) ≤ ⊤) (constOne ⊥)).1 topPt =
      2 := by
  change ∑ t ∈ (Set.toFinite _).toFinset, (1 : ℤ) = 2
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card]
  have huniv : {t : MulAction.fixedPoints (⊥ : Subgroup C₂) (C₂ ⧸ (⊥ : Subgroup C₂)) |
      Subgroup.quotientMapOfLE bot_le (t : C₂ ⧸ ⊥) = (topPt : C₂ ⧸ ⊤)} = Set.univ :=
    Set.eq_univ_of_forall fun _ => QuotientGroup.subsingleton_quotient_top.elim _ _
  rw [huniv, Set.ncard_univ, Nat.card_congr ((Equiv.subtypeUnivEquiv bot_fixed).trans
    QuotientGroup.quotientBot.toEquiv), card_C₂, Nat.cast_ofNat]

/-- `ρ_e(2·)` sends the constant map `1` of `(ρ_e ℤ)(C₂)` to the constant map `2`. -/
theorem coinducedMap_twice :
    ((coinducedMap (⊥ : Subgroup C₂) twiceW).app ⊤ (constOne ⊤)).1 topPt = 2 :=
  rfl

/-- For the sign module, `σ⋆ f (e) = f(eσ) = -1` when `f(e) = 1` (`σ` the generator). -/
theorem coinducedConj_sign (f : coinducedValue (⊥ : Subgroup C₂) SignZ ⊥)
    (hf : f.1 (botPt 1) = (1 : ℤ)) :
    (coinducedConj (⊥ : Subgroup C₂) SignZ (Multiplicative.ofAdd 1) (mem_bot_conj _) f).1
      (botPt 1) = (-1 : ℤ) := by
  have e := coinducedValue_bot_apply SignZ f ⟨Multiplicative.ofAdd 1, mem_normalizer_bot _⟩
  change f.1 (botPt (1 * Multiplicative.ofAdd 1)) = _
  rw [one_mul, e, hf]
  rfl

/-- The `W_{C₂}(e)`-action on `τ_e(ρ_e ℤ_sign)` is nontrivial: `σ • [f] ≠ [f]` when `f(e) = 1`. -/
theorem weylQuotientAction_sign (f : coinducedValue (⊥ : Subgroup C₂) SignZ ⊥)
    (hf : f.1 (botPt 1) = (1 : ℤ)) :
    (QuotientGroup.mk ⟨Multiplicative.ofAdd 1, mem_normalizer_bot _⟩ : W[(⊥ : Subgroup C₂)]) •
      (QuotientAddGroup.mk f : (coinduced (⊥ : Subgroup C₂) SignZ).weylQuotient ⊥) ≠
      QuotientAddGroup.mk f := by
  intro e
  change (QuotientAddGroup.mk (coinducedConj (⊥ : Subgroup C₂) SignZ (Multiplicative.ofAdd 1)
    (mem_bot_conj _) f) : (coinduced (⊥ : Subgroup C₂) SignZ).weylQuotient ⊥) =
      QuotientAddGroup.mk f at e
  have e' := QuotientAddGroup.eq.1 e
  rw [transferSubgroup_bot, AddSubgroup.mem_bot] at e'
  have e'' := neg_add_eq_zero.1 e'
  have h1 : (coinducedConj (⊥ : Subgroup C₂) SignZ (Multiplicative.ofAdd 1) (mem_bot_conj _)
      f).1 (botPt 1) = f.1 (botPt 1) := by rw [e'']
  rw [coinducedConj_sign f hf, hf] at h1
  exact (by decide : (-1 : ℤ) ≠ 1) h1

end MackeyFunctor.Sanity

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.MackeyFunctor

open MulAction

variable {G : Type*} [Group G]

/-- A subgroup acts on `G ⧸ K` through left multiplication. -/
theorem smul_coe {S K : Subgroup G} (s : S) (a : G) :
    s • (a : G ⧸ K) = ((s * a : G) : G ⧸ K) :=
  rfl

/-- Conjugate pairs of subgroups have the same relative index. -/
theorem relIndex_conj (g : G) {K H K' H' : Subgroup G} (hK : ∀ x, x ∈ K' ↔ g * x * g⁻¹ ∈ K)
    (hH : ∀ x, x ∈ H' ↔ g * x * g⁻¹ ∈ H) : K'.relIndex H' = K.relIndex H := by
  have eK : K' = K.comap (MulAut.conj g).toMonoidHom := by ext; simp [hK]
  have eH : H' = H.comap (MulAut.conj g).toMonoidHom := by ext; simp [hH]
  rw [eK, eH, Subgroup.relIndex_comap, Subgroup.map_comap_eq_self_of_surjective
    (MulAut.conj g).surjective]

/-- The stabilizer of `rK ∈ G ⧸ K` in `L` is `L ∩ rKr⁻¹`, as a subgroup of `L`. -/
theorem stabilizer_coe_eq {K L A : Subgroup G} (r : G)
    (hA : ∀ x, x ∈ A ↔ x ∈ L ∧ r⁻¹ * x * r ∈ K) :
    stabilizer L ((r : G) : G ⧸ K) = A.subgroupOf L := by
  ext l
  rw [mem_stabilizer_iff, Subgroup.mem_subgroupOf, hA, smul_coe,
    eq_comm, QuotientGroup.eq]
  simp [l.2, mul_assoc]

/-- `[L : L ∩ rKr⁻¹]` is the size of the `L`-orbit of `rK`. -/
theorem relIndex_eq_ncard_orbit {K L A : Subgroup G} (r : G)
    (hA : ∀ x, x ∈ A ↔ x ∈ L ∧ r⁻¹ * x * r ∈ K) :
    A.relIndex L = (orbit L ((r : G) : G ⧸ K)).ncard := by
  rw [Subgroup.relIndex, ← stabilizer_coe_eq r hA, index_stabilizer]

/-- The `H`-orbit of the base point of `G ⧸ K` is the disjoint union of the `L`-orbits of the
cosets `rK`, `r` running over a system of representatives of `L\H/K`. -/
theorem orbit_eq_biUnion {K L H : Subgroup G} (hL : L ≤ H) (R : Finset G)
    (hRH : ∀ r ∈ R, r ∈ H) (hR : ∀ h ∈ H, ∃! r, r ∈ R ∧ ∃ l ∈ L, ∃ k ∈ K, h = l * r * k) :
    orbit H ((1 : G) : G ⧸ K) = ⋃ r ∈ (R : Set G), orbit L ((r : G) : G ⧸ K) := by
  ext x
  simp only [mem_orbit_iff, Set.mem_iUnion, Finset.mem_coe, smul_coe,
    mul_one, Subtype.exists, exists_prop]
  constructor
  · rintro ⟨h, hH, rfl⟩
    obtain ⟨r, ⟨hr, l, hl, k, hk, rfl⟩, -⟩ := hR h hH
    refine ⟨r, hr, l, hl, ?_⟩
    rw [QuotientGroup.eq]
    simpa [mul_assoc] using hk
  · rintro ⟨r, hr, l, hl, rfl⟩
    exact ⟨l * r, H.mul_mem (hL hl) (hRH r hr), rfl⟩

/-- Distinct representatives of `L\H/K` have disjoint `L`-orbits in `G ⧸ K`. -/
theorem pairwiseDisjoint_orbit {K L H : Subgroup G} (R : Finset G) (hRH : ∀ r ∈ R, r ∈ H)
    (hR : ∀ h ∈ H, ∃! r, r ∈ R ∧ ∃ l ∈ L, ∃ k ∈ K, h = l * r * k) :
    (R : Set G).PairwiseDisjoint fun r => orbit L ((r : G) : G ⧸ K) := by
  intro r hr r' hr' hne
  refine Set.disjoint_left.2 fun x hx hx' => hne ?_
  obtain ⟨l, rfl⟩ := mem_orbit_iff.1 hx
  obtain ⟨l', hl'⟩ := mem_orbit_iff.1 hx'
  rw [smul_coe, smul_coe, QuotientGroup.eq] at hl'
  obtain ⟨r₀, -, huniq⟩ := hR r' (hRH r' hr')
  have h₁ := huniq r' ⟨hr', 1, L.one_mem, 1, K.one_mem, by simp⟩
  have h₂ := huniq r ⟨hr, (l' : G)⁻¹ * l, L.mul_mem (L.inv_mem l'.2) l.2,
    ((l : G) * r)⁻¹ * ((l' : G) * r'), by simpa using K.inv_mem hl', by group⟩
  exact h₂.trans h₁.symm

variable [Finite G]

/-- The double coset count `[H : K] = Σ_{r ∈ R} [L : L ∩ rKr⁻¹]`. -/
theorem relIndex_eq_sum {K L H : Subgroup G} (hL : L ≤ H) (R : Finset G)
    (hRH : ∀ r ∈ R, r ∈ H) (hR : ∀ h ∈ H, ∃! r, r ∈ R ∧ ∃ l ∈ L, ∃ k ∈ K, h = l * r * k)
    (A : G → Subgroup G) (hA : ∀ r x, x ∈ A r ↔ x ∈ L ∧ r⁻¹ * x * r ∈ K) :
    K.relIndex H = ∑ r ∈ R, (A r).relIndex L := by
  have hstab : stabilizer H ((1 : G) : G ⧸ K) = K.subgroupOf H := by
    ext h
    rw [mem_stabilizer_iff, Subgroup.mem_subgroupOf, smul_coe,
      mul_one, QuotientGroup.eq]
    simp
  rw [Subgroup.relIndex, ← hstab, index_stabilizer, orbit_eq_biUnion hL R hRH hR,
    Set.Finite.ncard_biUnion R.finite_toSet (fun _ _ => Set.toFinite _)
      (pairwiseDisjoint_orbit R hRH hR), finsum_mem_coe_finset]
  exact Finset.sum_congr rfl fun r _ => (relIndex_eq_ncard_orbit r (hA r)).symm

variable (G) in
/-- The constant `G`-Mackey functor `ℤ`: `res` and `g⋆` the identity, `tr^H_K = [H : K] · -`. -/
def constantZ : MackeyFunctor.{0} G where
  obj _ := ℤ
  addCommGroup _ := inferInstanceAs (AddCommGroup ℤ)
  res _ := AddMonoidHom.id ℤ
  tr {K H} _ := AddMonoidHom.mulLeft (K.relIndex H : ℤ)
  conj := fun _ {_ _} _ => AddMonoidHom.id ℤ
  res_self _ := rfl
  tr_self H := AddMonoidHom.ext fun x => by
    simp [Subgroup.relIndex_self]
  conj_of_mem _ _ _ := rfl
  res_res _ _ := rfl
  tr_tr {L K H} h₁ h₂ := AddMonoidHom.ext fun x => by
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft,
      ← Subgroup.relIndex_mul_relIndex L K H h₁ h₂, Nat.cast_mul]
    ring
  conj_conj := fun _ _ {_ _ _} _ _ _ => rfl
  tr_conj g {K H K' H'} hK hH _ _ := AddMonoidHom.ext fun x => by
    simp [relIndex_conj g hK hH]
  res_conj := fun _ {_ _ _ _} _ _ _ _ => rfl
  res_tr {K L H} hK hL R hRH hR A B hA hB := AddMonoidHom.ext fun x => by
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.finsetSum_apply, AddMonoidHom.id_apply,
      AddMonoidHom.coe_mulLeft, ← Finset.sum_mul, relIndex_eq_sum hL R hRH hR A hA,
      Nat.cast_sum]

variable (G) in
/-- The constant Green functor `ℤ`: the constant Mackey functor with the multiplication of `ℤ`;
Frobenius reciprocity is `[H : K] (x y) = ([H : K] x) y`. -/
def constantZGreen : GreenFunctor.{0} G :=
  { toMackeyFunctor := constantZ G
    mul := fun _ => (AddMonoidHom.mul : ℤ →+ ℤ →+ ℤ)
    one := fun _ => (1 : ℤ)
    mul_assoc := fun _ (x y z : ℤ) => _root_.mul_assoc x y z
    mul_comm := fun _ (x y : ℤ) => _root_.mul_comm x y
    one_mul := fun _ (x : ℤ) => _root_.one_mul x
    res_mul := fun _ _ _ => rfl
    res_one := fun _ => rfl
    conj_mul := fun _ {_ _} _ _ _ => rfl
    conj_one := fun _ {_ _} _ => rfl
    tr_mul_res := fun {K H} _ (x y : ℤ) => (_root_.mul_assoc (K.relIndex H : ℤ) x y).symm }

variable (G) in
/-- Multiplication by `2`, an endomorphism of the constant Mackey functor `ℤ`. -/
def twice : MackeyFunctor.Hom (constantZ G) (constantZ G) where
  app _ := AddMonoidHom.mulLeft (2 : ℤ)
  app_res _ := AddMonoidHom.ext fun _ => rfl
  app_tr {K H} _ := AddMonoidHom.ext fun x => mul_left_comm (2 : ℤ) (K.relIndex H : ℤ) x
  app_conj _ {_ _} _ := AddMonoidHom.ext fun _ => rfl

/-- The cyclic group of order two. -/
abbrev C₂ := Multiplicative (ZMod 2)

/-- The constant `C₂`-Mackey functor `ℤ` (`tr^{C₂}_e` is multiplication by `2`).
See more: Schwede, Global homotopy theory, Definition 3.4.15 (constant Mackey functor `ℤ`). -/
def constantZC₂ : MackeyFunctor.{0} C₂ := constantZ C₂

/-- The constant `C₂`-Green functor `ℤ`.
See more: Schwede, Global homotopy theory, p. 320 (Green functors). -/
def constantZGreenC₂ : GreenFunctor.{0} C₂ := constantZGreen C₂

/-- Multiplication by `2` on the constant `C₂`-Mackey functor `ℤ`.
See more: Schwede, Global homotopy theory, p. 320 (morphisms of Mackey functors). -/
def twiceC₂ : MackeyFunctor.Hom constantZC₂ constantZC₂ := twice C₂

/-- Nondegeneracy: in `constantZC₂`, `tr^{C₂}_e 1 = 2`. -/
theorem constantZC₂_tr_one :
    constantZC₂.tr (bot_le : (⊥ : Subgroup C₂) ≤ ⊤) (1 : ℤ) = (2 : ℤ) := by
  change ((⊥ : Subgroup C₂).relIndex ⊤ : ℤ) * 1 = 2
  rw [Subgroup.relIndex_top_right, Subgroup.index_bot, Nat.card_eq_fintype_card]
  rfl

/-- Nondegeneracy: `twiceC₂` is not the identity at the trivial subgroup. -/
theorem twiceC₂_app_ne : twiceC₂.app ⊥ (1 : ℤ) ≠ (1 : ℤ) := by
  change (2 : ℤ) * 1 ≠ 1
  norm_num

end HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.MackeyFunctor
