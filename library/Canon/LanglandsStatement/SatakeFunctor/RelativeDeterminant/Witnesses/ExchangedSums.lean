import Canon.LanglandsStatement.SatakeFunctor.RelativeDeterminant.Witnesses.DirectSums
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.FieldTriples
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.FreeQuotients
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.SameQuotients

/-!
# Sums of lattices of which one summand changes after the other

## Main results

* `LanglandsStatement.RelativeDet.mul_comm_of_mem`: the sign of an exchange in the exterior algebra.
* `LanglandsStatement.RelativeDet.carries_sum_fst`, `carries_sum_snd`: what is carried by the
  canonical isomorphisms for a common summand.
* `LanglandsStatement.RelativeDet.carries_sum_composite`, `carries_sum_exchanged`: what is carried
  by their composites in the two orders.
-/

noncomputable section

universe u

namespace LanglandsStatement.RelativeDet

open ExteriorAlgebra

section Signs

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

theorem involute_of_mem {p : ℕ} {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^p M) :
    CliffordAlgebra.involute x = (-1 : R) ^ p • x := by
  have hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) (p : ZMod 2) :=
    Submodule.mem_iSup_of_mem ⟨p, rfl⟩ hx
  rcases Nat.even_or_odd p with h | h
  · rw [h.neg_one_pow, one_smul]
    exact CliffordAlgebra.involute_eq_of_mem_even (h.natCast_zmod_two ▸ hx)
  · rw [h.neg_one_pow, neg_one_smul]
    exact CliffordAlgebra.involute_eq_of_mem_odd (h.natCast_zmod_two ▸ hx)

/-- Two homogeneous elements are exchanged with a sign. -/
theorem mul_comm_of_mem {p q : ℕ} {x y : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^p M)
    (hy : y ∈ ⋀[R]^q M) : x * y = (-1 : R) ^ (p * q) • (y * x) := by
  have h := involute_of_mem hx
  rcases Nat.even_or_odd p with hp | hp
  · rw [hp.neg_one_pow, one_smul] at h
    rw [(hp.mul_right q).neg_one_pow, one_smul]
    exact mul_comm_of_involute_eq h y
  · rw [hp.neg_one_pow, neg_one_smul] at h
    rw [pow_mul, hp.neg_one_pow, mul_eq_of_involute_eq_neg h, involute_of_mem hy, smul_mul_assoc]

theorem map_mem_exteriorPower {N : Type u} [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) {p : ℕ}
    {x : ExteriorAlgebra R M} (hx : x ∈ ⋀[R]^p M) : map f x ∈ ⋀[R]^p N := by
  have h : (LinearMap.range (ι R)).map (map f).toLinearMap ≤ LinearMap.range (ι R) := by
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨f v, (map_apply_ι f v).symm⟩
  exact pow_le_pow_left' h p ((Submodule.map_pow _ (map f) p).le ⟨x, hx, rfl⟩)

end Signs

theorem map_mem_of_surjective {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {f : M →ₗ[R] N} (hf : Function.Surjective f)
    {x : ExteriorAlgebra R M} (hx : x ∈ determinant R M) : map f x ∈ determinant R N := fun v => by
  obtain ⟨w, rfl⟩ := hf v
  rw [← map_apply_ι, ← map_mul, hx w, map_zero]

section Extension

variable {R A B : Type u} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  {N₀ N₁ P₀ P₁ M : Type u} [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀]
  [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] [AddCommGroup P₀]
  [Module B P₀] [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁] [Module B P₁] [Module R P₁]
  [IsScalarTower R B P₁] [AddCommGroup M] [Module B M] [Module R M] [IsScalarTower R B M]
  {J : Ideal A} {Γ : Submodule A (N₀ × N₁)} {JB : Ideal B} {ΓB : Submodule B (P₀ × P₁)}
  {π₀ : P₀ →ₗ[R] N₀} {π₁ : P₁ →ₗ[R] N₁}

/-- What the canonical isomorphism carries for a lattice `K` that is smaller than the preimage of
one on the smaller disc: the common part `M` is multiplied from the right. -/
theorem IsExtensionOf.carries_mul {e : relativeDetLine R J Γ ≃ₗ[R] relativeDetLine R JB ΓB}
    (he : IsExtensionOf π₀ π₁ e) (h₁ : ∀ p ∈ ΓB, p.2 = 0 → p = 0) {ω : relativeDetLine R J Γ}
    {L : CommonLattice R J Γ} {K : CommonLattice R JB ΓB} {S : Submodule B M} {s : M →ₗ[B] P₀ × P₁}
    (hs : ∀ m, s m ∈ ΓB ∧ (π₀ (s m).1, π₁ (s m).2) ∈ L.pairs) (hS : ∀ m ∈ S, s m ∈ K.pairs)
    (hK : ∀ p ∈ K.pairs, (π₀ p.1, π₁ p.2) ∈ L.pairs)
    (h : ∀ p ∈ ΓB, (π₀ p.1, π₁ p.2) ∈ L.pairs → ∃ m, p - s m ∈ K.pairs)
    {x : ExteriorAlgebra R P₀} {y : ExteriorAlgebra R P₁}
    (hxy : Carries ω.1 L (map π₀ x) (map π₁ y)) {m : ExteriorAlgebra R M}
    (hm : classOf S m ∈ determinant R (M ⧸ S)) :
    Carries (e ω).1 K (x * map (.fst R P₀ P₁ ∘ₗ s.restrictScalars R) m)
      (y * map (.snd R P₀ P₁ ∘ₗ s.restrictScalars R) m) := by
  obtain ⟨T, q₀, q₁, hT, g₀, g₁, H⟩ := he.2 L
  let t : M →ₗ[B] T.pairs := s.codRestrict T.pairs fun m => (hT _ (hs m).1).2 (hs m).2
  have ht : S ≤ (K.pairs.submoduleOf T.pairs).comap t := hS
  have hu : classOf (K.pairs.submoduleOf T.pairs) (map (t.restrictScalars R) m) ∈
      determinant R (T.pairs ⧸ _) := by
    have := map_mem_of_surjective (f := (S.mapQ _ t ht).restrictScalars R) (fun v => by
      obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      obtain ⟨m, hm⟩ := h p.1 (T.2.1 p.2) ((hT _ (T.2.1 p.2)).1 p.2)
      exact ⟨Submodule.Quotient.mk m, Eq.symm <| (Submodule.Quotient.eq _).2
        (show p - t m ∈ K.pairs.submoduleOf T.pairs from hm)⟩) hm
    rw [classOf, map_map] at this ⊢
    exact this
  have := Carries.mul h₁ (e ω).2 (fun p hp => (hT p (K.2.1 hp)).2 (hK p hp))
    (Carries.of_map g₀ g₁ ((comp_determinantMap_iff g₀ g₁).1 (H ω)) hxy) hu
  rw [map_map, map_map] at this
  exact this

end Extension

section Sums

variable {R A N₀ N₁ M₀ M₁ : Type u} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup N₀]
  [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁] [Module A N₁] [Module R N₁]
  [IsScalarTower R A N₁] [AddCommGroup M₀] [Module A M₀] [Module R M₀] [IsScalarTower R A M₀]
  [AddCommGroup M₁] [Module A M₁] [Module R M₁] [IsScalarTower R A M₁] {J : Ideal A}
  {Γ : Submodule A (N₀ × N₁)} {Γ' : Submodule A (M₀ × M₁)}

/-- What is carried by the canonical isomorphism for a common second summand. -/
theorem carries_sum_fst {S : Submodule A M₀} (hS : IsLattice R J S)
    (h₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0) {e : relativeDetLine R J Γ ≃ₗ[R]
      relativeDetLine R J (sumPairs Γ (LinearMap.id : M₀ →ₗ[A] M₀).graph)}
    (he : IsExtensionOf (.fst R N₀ M₀) (.fst R N₁ M₀) e) {ω : relativeDetLine R J Γ}
    {L : CommonLattice R J Γ} {x z} (h : Carries ω.1 L x z) {m : ExteriorAlgebra R M₀}
    (hm : classOf S m ∈ determinant R (M₀ ⧸ S)) :
    Carries (e ω).1 (L.sum (diagonalLattice hS)) (map (.inl R N₀ M₀) x * map (.inr R N₀ M₀) m)
      (map (.inl R N₁ M₀) z * map (.inr R N₁ M₀) m) :=
  he.carries_mul (L := L) (K := L.sum (diagonalLattice hS)) (S := S)
    (s := (LinearMap.inr A N₀ M₀).prod (.inr A N₁ M₀)) (sumPairs_snd h₁ graph_id_snd)
    (fun m => ⟨⟨zero_mem Γ, rfl⟩, zero_mem L.pairs⟩) (fun m hm => ⟨zero_mem L.pairs, m, hm, rfl⟩)
    (fun p hp => hp.1) (fun p hp hp' => ⟨p.1.2, by
      refine ⟨?_, 0, zero_mem S, ?_⟩
      · change (p.1.1 - 0, p.2.1 - 0) ∈ L.pairs
        rwa [sub_zero, sub_zero]
      · change (0, 0) = (p.1.2 - p.1.2, p.2.2 - p.1.2)
        rw [sub_self, show p.2.2 = p.1.2 from hp.2, sub_self]⟩)
    (by rwa [map_map, map_map, LinearMap.fst_comp_inl, LinearMap.fst_comp_inl, map_id, map_id]) hm

/-- What is carried by the canonical isomorphism for a common first summand. -/
theorem carries_sum_snd {S : Submodule A N₀} (hS : IsLattice R J S)
    (h₁ : ∀ p ∈ Γ', p.2 = 0 → p = 0) {e : relativeDetLine R J Γ' ≃ₗ[R]
      relativeDetLine R J (sumPairs (LinearMap.id : N₀ →ₗ[A] N₀).graph Γ')}
    (he : IsExtensionOf (.snd R N₀ M₀) (.snd R N₀ M₁) e) {ω : relativeDetLine R J Γ'}
    {L : CommonLattice R J Γ'} {x z} (h : Carries ω.1 L x z) {n : ExteriorAlgebra R N₀}
    (hn : classOf S n ∈ determinant R (N₀ ⧸ S)) :
    Carries (e ω).1 ((diagonalLattice hS).sum L) (map (.inr R N₀ M₀) x * map (.inl R N₀ M₀) n)
      (map (.inr R N₀ M₁) z * map (.inl R N₀ M₁) n) :=
  he.carries_mul (L := L) (K := (diagonalLattice hS).sum L) (S := S)
    (s := (LinearMap.inl A N₀ M₀).prod (.inl A N₀ M₁)) (sumPairs_snd graph_id_snd h₁)
    (fun n => ⟨⟨rfl, zero_mem Γ'⟩, zero_mem L.pairs⟩) (fun n hn => ⟨⟨n, hn, rfl⟩, zero_mem L.pairs⟩)
    (fun p hp => hp.2) (fun p hp hp' => ⟨p.1.1, by
      refine ⟨⟨0, zero_mem S, ?_⟩, ?_⟩
      · change (0, 0) = (p.1.1 - p.1.1, p.2.1 - p.1.1)
        rw [sub_self, show p.2.1 = p.1.1 from hp.1, sub_self]
      · change (p.1.2 - 0, p.2.2 - 0) ∈ L.pairs
        rwa [sub_zero, sub_zero]⟩)
    (by rwa [map_map, map_map, LinearMap.snd_comp_inr, LinearMap.snd_comp_inr, map_id, map_id]) hn

/-- The other order: the second summand changes first. -/
theorem isTriple_sum_exchanged (L : CommonLattice R J Γ) (L' : CommonLattice R J Γ') : IsTriple
    ((sumPairs (LinearMap.id : N₀ →ₗ[A] N₀).graph L'.pairs).comap
      (LinearMap.id.prodMap (.fst A _ _)) ⊓
      (sumPairs L.pairs (LinearMap.id : M₁ →ₗ[A] M₁).graph).comap (.snd A (N₀ × M₀) _))
    ((diagonalLattice L.2.2.1).sum L') (L.sum (diagonalLattice L'.2.2.2)) (L.sum L') := by
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rintro ⟨a, b⟩ ⟨⟨n, ⟨q, hq, hn⟩, e⟩, h⟩
    have ha : n = a.1 := (Prod.ext_iff.1 e).1
    have hb : n = b.1 := (Prod.ext_iff.1 e).2
    exact ⟨(a, b, (q.2, b.2)), ⟨⟨hb.symm.trans ha, h⟩,
      ((Prod.ext (hn.trans hb) rfl : q = (b.1, q.2)) ▸ hq), rfl⟩, rfl⟩
  · rintro _ ⟨⟨a, b, c⟩, ⟨⟨e, h'⟩, h, -⟩, rfl⟩
    exact ⟨⟨a.1, ⟨_, h, e⟩, Prod.ext rfl e.symm⟩, h'⟩
  · rintro ⟨b, c⟩ ⟨h, n, ⟨q, hq, hn⟩, e⟩
    have hb : n = b.2 := (Prod.ext_iff.1 e).1
    have hc : n = c.2 := (Prod.ext_iff.1 e).2
    exact ⟨((b.1, q.1), b, c), ⟨⟨rfl, ((Prod.ext rfl (hn.trans hb) : q = (q.1, b.2)) ▸ hq)⟩,
      h, hc.symm.trans hb⟩, rfl⟩
  · rintro _ ⟨⟨a, b, c⟩, ⟨⟨-, h'⟩, h, e⟩, rfl⟩
    exact ⟨h, b.2, ⟨_, h', rfl⟩, Prod.ext rfl e.symm⟩
  · rintro ⟨a, c⟩ ⟨h, h'⟩
    exact ⟨(a, (a.1, c.2), c), ⟨⟨rfl, h'⟩, h, rfl⟩, rfl⟩
  · rintro _ ⟨⟨a, b, c⟩, ⟨⟨e, h'⟩, h, e'⟩, rfl⟩
    have e : b.1 = a.1 := e
    have e' : c.2 = b.2 := e'
    have h : (b.1, c.1) ∈ L.pairs := h
    have h' : (a.2, b.2) ∈ L'.pairs := h'
    exact ⟨show (a.1, c.1) ∈ L.pairs from e ▸ h, show (a.2, c.2) ∈ L'.pairs from e' ▸ h'⟩

end Sums

theorem Carries.const_smul {R A N₀ N₁ : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁]
    [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] {J : Ideal A} {Γ : Submodule A (N₀ × N₁)}
    {ω : Family R J Γ} {L : CommonLattice R J Γ} {x y} (c : R) (h : Carries ω L x y) :
    Carries ω L (c • x) (c • y) := by
  have e : c • classOf L.left x = classOf L.left (c • x) := (map_smul _ c x).symm
  exact ⟨e ▸ Submodule.smul_mem _ c h.1, ((congrArg (fun z => (ω L z).1) (Subtype.ext e.symm)).trans
    (congrArg Subtype.val ((ω L).map_smul c ⟨_, h.1⟩))).trans
      ((congrArg (c • ·) h.2).trans (map_smul _ c y).symm)⟩

section Fields

open Module (finrank)

open scoped TensorProduct

variable {F A N₀ N₁ M₀ M₁ : Type u} [Field F] [CommRing A] [Algebra F A] [AddCommGroup N₀]
  [Module A N₀] [Module F N₀] [IsScalarTower F A N₀] [AddCommGroup N₁] [Module A N₁] [Module F N₁]
  [IsScalarTower F A N₁] [AddCommGroup M₀] [Module A M₀] [Module F M₀] [IsScalarTower F A M₀]
  [AddCommGroup M₁] [Module A M₁] [Module F M₁] [IsScalarTower F A M₁] {J : Ideal A}
  {Γ : Submodule A (N₀ × N₁)} {Γ' : Submodule A (M₀ × M₁)}

/-- Elements of the determinant of a quotient are classes of homogeneous elements. -/
theorem exists_homogeneous {S : Submodule A N₀} (hS : IsLattice F J S)
    {c : ExteriorAlgebra F (N₀ ⧸ S)} (hc : c ∈ determinant F (N₀ ⧸ S)) :
    ∃ x ∈ ⋀[F]^(finrank F (N₀ ⧸ S)) N₀, classOf S x = c := by
  have := hS.1
  have h : (LinearMap.range (ι F : N₀ →ₗ[F] _)).map (classOf (R := F) S).toLinearMap =
      LinearMap.range (ι F) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨S.mkQ v, (map_apply_ι (S.mkQ.restrictScalars F) v).symm⟩
    · rintro _ ⟨w, rfl⟩
      obtain ⟨v, rfl⟩ := S.mkQ_surjective w
      exact ⟨_, ⟨v, rfl⟩, map_apply_ι (S.mkQ.restrictScalars F) v⟩
  rw [determinant_eq_of_free, exteriorPower, ← h, ← Submodule.map_pow] at hc
  exact hc

theorem exists_carries_homogeneous (ω : relativeDetLine F J Γ) {L : CommonLattice F J Γ}
    {x : ExteriorAlgebra F N₀} (hx : classOf L.left x ∈ determinant F (N₀ ⧸ L.left)) :
    ∃ z ∈ ⋀[F]^(finrank F (N₁ ⧸ L.right)) N₁, Carries ω.1 L x z := by
  obtain ⟨z, h⟩ := Carries.exists_right ω.1 hx
  obtain ⟨z', hz', e⟩ := exists_homogeneous L.2.2.2 h.right_mem
  exact ⟨z', hz', h.congr_right e.symm⟩

/-- The determinant of a quotient by a sum consists of sums of products. -/
theorem sum_induction {S : Submodule A N₀} (hS : IsLattice F J S) {S' : Submodule A M₀}
    (hS' : IsLattice F J S') {T : Submodule A (N₀ × M₀)} (hT : T = S.prod S')
    {motive : ExteriorAlgebra F ((N₀ × M₀) ⧸ T) → Prop} (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (mul : ∀ x ∈ ⋀[F]^(finrank F (N₀ ⧸ S)) N₀, ∀ y ∈ ⋀[F]^(finrank F (M₀ ⧸ S')) M₀,
      classOf S x ∈ determinant F (N₀ ⧸ S) → classOf S' y ∈ determinant F (M₀ ⧸ S') →
        motive (classOf T (map (.inl F N₀ M₀) x * map (.inr F N₀ M₀) y)))
    {c : ExteriorAlgebra F ((N₀ × M₀) ⧸ T)} (hc : c ∈ determinant F ((N₀ × M₀) ⧸ T)) :
    motive c := by
  subst hT
  have := hS.1
  have := hS'.1
  let q : ((N₀ × M₀) ⧸ S.prod S') →ₗ[F] N₀ ⧸ S :=
    ((S.prod S').mapQ S (.fst A N₀ M₀) fun _ h => h.1).restrictScalars F
  let i : (M₀ ⧸ S') →ₗ[F] (N₀ × M₀) ⧸ S.prod S' :=
    (S'.mapQ (S.prod S') (.inr A N₀ M₀) fun _ h => ⟨zero_mem S, h⟩).restrictScalars F
  have hi : Function.Injective i := (injective_iff_map_eq_zero i).2 fun v hv => by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact (Submodule.Quotient.mk_eq_zero _).2 ((Submodule.Quotient.mk_eq_zero _).1 hv).2
  have hq : Function.Surjective q := fun v => by
    obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact ⟨Submodule.Quotient.mk (n, 0), rfl⟩
  have h : Function.Exact i q := fun v => by
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    refine ⟨fun hp => ⟨Submodule.Quotient.mk p.2, (Submodule.Quotient.eq _).2 ⟨?_, ?_⟩⟩, ?_⟩
    · change 0 - p.1 ∈ S
      rw [zero_sub]
      exact neg_mem ((Submodule.Quotient.mk_eq_zero _).1 hp)
    · change p.2 - p.2 ∈ S'
      rw [sub_self]
      exact zero_mem S'
    · rintro ⟨v, hv⟩
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      rw [← hv]
      exact (Submodule.Quotient.mk_eq_zero _).2 (zero_mem S)
  refine determinant_induction hi h hq zero add (fun x u hx hu => ?_) hc
  obtain ⟨n, hn, hnx⟩ := exists_homogeneous hS hx
  obtain ⟨m, hm, rfl⟩ := exists_homogeneous hS' hu
  have := mul n hn m hm (hnx ▸ hx) hu
  have e : map q x = map q (classOf (S.prod S') (map (.inl F N₀ M₀) n)) := by
    rw [← hnx, classOf, classOf, map_map, map_map]
    rfl
  have e' : map i (classOf S' m) = classOf (S.prod S') (map (.inr F N₀ M₀) m) := by
    rw [classOf, classOf, map_map, map_map]
    rfl
  rw [mul_map_eq hi h hq e hu, e', ← map_mul]
  exact this

/-- Elements of the relative determinant of a sum are compared on products. -/
theorem eq_smul_of_carries {L : CommonLattice F J Γ} {L' : CommonLattice F J Γ'}
    (h₀ : ∀ p ∈ sumPairs Γ Γ', p.1 = 0 → p = 0) (h₁ : ∀ p ∈ sumPairs Γ Γ', p.2 = 0 → p = 0)
    {η η' : relativeDetLine F J (sumPairs Γ Γ')} {c : F}
    (h : ∀ x ∈ ⋀[F]^(finrank F (N₀ ⧸ L.left)) N₀, ∀ m ∈ ⋀[F]^(finrank F (M₀ ⧸ L'.left)) M₀,
      classOf L.left x ∈ determinant F (N₀ ⧸ L.left) →
        classOf L'.left m ∈ determinant F (M₀ ⧸ L'.left) → ∃ y,
          Carries η.1 (L.sum L') (map (.inl F N₀ M₀) x * map (.inr F N₀ M₀) m) y ∧
            Carries η'.1 (L.sum L') (map (.inl F N₀ M₀) x * map (.inr F N₀ M₀) m) (c • y)) :
    η' = c • η := by
  refine (bijective_valueAt h₀ h₁ (exists_common_le h₀ h₁) (L.sum L')).1
    (LinearMap.ext fun X => Subtype.ext ?_)
  have key : ∃ v y, classOf (L.sum L').left v = X ∧ Carries η.1 (L.sum L') v y ∧
      Carries η'.1 (L.sum L') v (c • y) :=
    sum_induction L.2.2.1 L'.2.2.1 map_fst_sumPairs (motive := fun X => ∃ v y,
      classOf (L.sum L').left v = X ∧ Carries η.1 (L.sum L') v y ∧
        Carries η'.1 (L.sum L') v (c • y))
      ⟨0, 0, map_zero _, .zero _ _, (smul_zero c : c • (0 : ExteriorAlgebra F (N₁ × M₁)) = 0).symm ▸
        .zero _ _⟩
      (fun _ _ ⟨v, y, hv, k, k'⟩ ⟨v', y', hv', l, l'⟩ => ⟨v + v', y + y',
        (map_add _ v v').trans (congrArg₂ _ hv hv'), k.add l, (smul_add c y y').symm ▸ k'.add l'⟩)
      (fun x hx m hm hxL hmL => (h x hx m hm hxL hmL).elim fun y k => ⟨_, y, rfl, k⟩) X.2
  obtain ⟨v, y, hv, k, k'⟩ := key
  rw [show X = ⟨_, k.1⟩ from Subtype.ext hv.symm]
  exact k'.2.trans ((map_smul _ c y).trans (congrArg (c • ·) k.2.symm))

variable (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (h₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
  (h₀' : ∀ p ∈ Γ', p.1 = 0 → p = 0) (h₁' : ∀ p ∈ Γ', p.2 = 0 → p = 0) {L : CommonLattice F J Γ}
  {L' : CommonLattice F J Γ'} {ω : relativeDetLine F J Γ} {ω' : relativeDetLine F J Γ'} {a b : ℕ}
  {x : ExteriorAlgebra F N₀} {z : ExteriorAlgebra F N₁} {m : ExteriorAlgebra F M₀}
  {w : ExteriorAlgebra F M₁} (hxz : Carries ω.1 L x z) (hmw : Carries ω'.1 L' m w)

include h₀ h₁ h₀' h₁' hxz hmw

/-- What is carried when the first summand changes first. -/
theorem carries_sum_composite {e₀ : relativeDetLine F J Γ ≃ₗ[F]
      relativeDetLine F J (sumPairs Γ (LinearMap.id : M₀ →ₗ[A] M₀).graph)}
    (he₀ : IsExtensionOf (.fst F N₀ M₀) (.fst F N₁ M₀) e₀) {e₁ : relativeDetLine F J Γ' ≃ₗ[F]
      relativeDetLine F J (sumPairs (LinearMap.id : N₁ →ₗ[A] N₁).graph Γ')}
    (he₁ : IsExtensionOf (.snd F N₁ M₀) (.snd F N₁ M₁) e₁)
    {γ : relativeDetLine F J (sumPairs Γ (LinearMap.id : M₀ →ₗ[A] M₀).graph) ⊗[F]
      relativeDetLine F J (sumPairs (LinearMap.id : N₁ →ₗ[A] N₁).graph Γ') ≃ₗ[F]
        relativeDetLine F J (sumPairs Γ Γ')} (hγ : IsComposite γ) (hz : z ∈ ⋀[F]^a N₁)
    (hm : m ∈ ⋀[F]^b M₀) : Carries (γ (e₀ ω ⊗ₜ e₁ ω')).1 (L.sum L')
      (map (.inl F N₀ M₀) x * map (.inr F N₀ M₀) m)
      ((-1 : F) ^ (a * b) • (map (.inr F N₁ M₁) w * map (.inl F N₁ M₁) z)) := by
  have a₀ := sumPairs_fst h₀ (graph_id_fst (B := A) (N₀ := M₀))
  have a₁ := sumPairs_snd h₁ (graph_id_snd (B := A) (N₀ := M₀))
  have b₀ := sumPairs_fst (graph_id_fst (B := A) (N₀ := N₁)) h₀'
  have b₁ := sumPairs_snd (graph_id_snd (B := A) (N₀ := N₁)) h₁'
  refine hγ.composesAt_of_field a₀ a₁ b₀ b₁ (sumPairs_fst h₀ h₀') (sumPairs_snd h₁ h₁')
    (isTriple_sum L L') (e₀ ω) (e₁ ω') _ _ _ (carries_sum_fst L'.2.2.1 h₁ he₀ hxz hmw.1) ?_
  rw [mul_comm_of_mem (map_mem_exteriorPower (.inl F N₁ M₀) hz)
    (map_mem_exteriorPower (.inr F N₁ M₀) hm)]
  exact (carries_sum_snd L.2.2.2 h₁' he₁ hmw hxz.right_mem).const_smul _

/-- What is carried when the second summand changes first. -/
theorem carries_sum_exchanged {e₀ : relativeDetLine F J Γ ≃ₗ[F]
      relativeDetLine F J (sumPairs Γ (LinearMap.id : M₁ →ₗ[A] M₁).graph)}
    (he₀ : IsExtensionOf (.fst F N₀ M₁) (.fst F N₁ M₁) e₀) {e₁ : relativeDetLine F J Γ' ≃ₗ[F]
      relativeDetLine F J (sumPairs (LinearMap.id : N₀ →ₗ[A] N₀).graph Γ')}
    (he₁ : IsExtensionOf (.snd F N₀ M₀) (.snd F N₀ M₁) e₁)
    {γ : relativeDetLine F J (sumPairs (LinearMap.id : N₀ →ₗ[A] N₀).graph Γ') ⊗[F]
      relativeDetLine F J (sumPairs Γ (LinearMap.id : M₁ →ₗ[A] M₁).graph) ≃ₗ[F]
        relativeDetLine F J (sumPairs Γ Γ')} (hγ : IsComposite γ) (hw : w ∈ ⋀[F]^a M₁)
    (hx : x ∈ ⋀[F]^b N₀) : Carries (γ (e₁ ω' ⊗ₜ e₀ ω)).1 (L.sum L')
      (map (.inr F N₀ M₀) m * map (.inl F N₀ M₀) x)
      ((-1 : F) ^ (a * b) • (map (.inl F N₁ M₁) z * map (.inr F N₁ M₁) w)) := by
  have a₀ := sumPairs_fst h₀ (graph_id_fst (B := A) (N₀ := M₁))
  have a₁ := sumPairs_snd h₁ (graph_id_snd (B := A) (N₀ := M₁))
  have b₀ := sumPairs_fst (graph_id_fst (B := A) (N₀ := N₀)) h₀'
  have b₁ := sumPairs_snd (graph_id_snd (B := A) (N₀ := N₀)) h₁'
  refine hγ.composesAt_of_field b₀ b₁ a₀ a₁ (sumPairs_fst h₀ h₀') (sumPairs_snd h₁ h₁')
    (isTriple_sum_exchanged L L') (e₁ ω') (e₀ ω) _ _ _
    (carries_sum_snd L.2.2.1 h₁' he₁ hmw hxz.1) ?_
  rw [mul_comm_of_mem (map_mem_exteriorPower (.inr F N₀ M₁) hw)
    (map_mem_exteriorPower (.inl F N₀ M₁) hx)]
  exact (carries_sum_fst L'.2.2.2 h₁ he₀ hxz hmw.right_mem).const_smul _

end Fields

end LanglandsStatement.RelativeDet
