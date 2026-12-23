/-
The prefactorization algebra of elements with products of disjoint opens.
-/
import Canon.FieldTheory.WeissDescent

/-!
# Prefactorization algebras of elements with products on disjoint opens

Submodules `S U p` of one module that grow with the open `U` form a prefactorization algebra with
inclusions as extension maps as soon as the differential and a product of elements of disjoint
opens satisfy the laws there.  Unlike `IsCommDGAlgebraOn.exists_isAlgebraOfElements`, nothing is
asked of the product of two elements of one open.

## Main results

* `exists_isAlgebraOfElements_of_disjoint`: the prefactorization algebra.
-/

open CategoryTheory TopologicalSpace

universe u v w

variable {R : Type u} [CommRing R] {V : Type v} [AddCommGroup V] [Module R V] {X : Type w}
  [TopologicalSpace X] (S : Opens X → ℤ → Submodule R V) (one : V) (mul : V → V → V) (d : V → V)

/-- **The prefactorization algebra of the elements**, from the laws on disjoint opens. -/
theorem exists_isAlgebraOfElements_of_disjoint
    (hmono : ∀ {U W : Opens X}, U ≤ W → ∀ p, S U p ≤ S W p)
    (hone : one ∈ S ⊥ 0)
    (hd : ∀ U p, ∀ a ∈ S U p, d a ∈ S U (p + 1))
    (hd_add : ∀ U p, ∀ a ∈ S U p, ∀ b ∈ S U p, d (a + b) = d a + d b)
    (hd_smul : ∀ U p, ∀ (c : R), ∀ a ∈ S U p, d (c • a) = c • d a)
    (hd_d : ∀ U p, ∀ a ∈ S U p, d (d a) = 0)
    (hmul : ∀ {U U' W : Opens X}, U ≤ W → U' ≤ W → Disjoint U U' → ∀ p q,
      ∀ a ∈ S U p, ∀ b ∈ S U' q, mul a b ∈ S W (p + q))
    (hadd : ∀ {U U' : Opens X}, Disjoint U U' → ∀ p q,
      ∀ a ∈ S U p, ∀ a' ∈ S U p, ∀ b ∈ S U' q, mul (a + a') b = mul a b + mul a' b)
    (hsmul : ∀ {U U' : Opens X}, Disjoint U U' → ∀ p q, ∀ (c : R),
      ∀ a ∈ S U p, ∀ b ∈ S U' q, mul (c • a) b = c • mul a b)
    (hcomm : ∀ {U U' : Opens X}, Disjoint U U' → ∀ p q,
      ∀ a ∈ S U p, ∀ b ∈ S U' q, mul a b = (p * q).negOnePow • mul b a)
    (hassoc : ∀ {U U' U'' : Opens X}, Disjoint U U' → Disjoint U' U'' → Disjoint U U'' →
      ∀ p q r, ∀ a ∈ S U p, ∀ b ∈ S U' q, ∀ c ∈ S U'' r, mul (mul a b) c = mul a (mul b c))
    (hone_mul : ∀ U p, ∀ a ∈ S U p, mul one a = a)
    (hleib : ∀ {U U' : Opens X}, Disjoint U U' → ∀ p q, ∀ a ∈ S U p, ∀ b ∈ S U' q,
      d (mul a b) = mul (d a) b + p.negOnePow • mul a (d b)) :
    ∃ (F : PrefactorizationAlgebra.{v} R X) (e : ∀ U p, (F.obj U).X p →ₗ[R] V),
      F.IsAlgebraOfElements e (fun U p => (S U p : Set V)) one mul d := by
  have hadd' : ∀ {U U' : Opens X}, Disjoint U U' → ∀ p q,
      ∀ a ∈ S U p, ∀ b ∈ S U' q, ∀ b' ∈ S U' q, mul a (b + b') = mul a b + mul a b' :=
    fun h p q a ha b hb b' hb' => by
      rw [hcomm h p q a ha _ (add_mem hb hb'), hadd h.symm q p b hb b' hb' a ha, smul_add,
        ← hcomm h p q a ha b hb, ← hcomm h p q a ha b' hb']
  have hsmul' : ∀ {U U' : Opens X}, Disjoint U U' → ∀ p q, ∀ (c : R),
      ∀ a ∈ S U p, ∀ b ∈ S U' q, mul a (c • b) = c • mul a b :=
    fun h p q c a ha b hb => by
      rw [hcomm h p q a ha _ ((S _ q).smul_mem c hb), hsmul h.symm q p c b hb a ha, smul_comm,
        ← hcomm h p q a ha b hb]
  let C : Opens X → CochainComplex (ModuleCat.{v} R) ℤ := fun U =>
    CochainComplex.of (fun p => ModuleCat.of R (S U p))
      (fun p => ModuleCat.ofHom
        { toFun := fun a => (⟨d a.1, hd U p a.1 a.2⟩ : S U (p + 1))
          map_add' := fun a b => Subtype.ext (hd_add U p a.1 a.2 b.1 b.2)
          map_smul' := fun c a => Subtype.ext (hd_smul U p c a.1 a.2) })
      fun p => by ext a; exact hd_d U p a.1 a.2
  have hC : ∀ U p (a : S U p),
      Subtype.val (show S U (p + 1) from (C U).d p (p + 1) a) = d a.1 := fun U p a => by
    simp [C, CochainComplex.of_d]
  let F : PrefactorizationAlgebra.{v} R X :=
    { obj := C
      extend := fun {U W} hU =>
        { f := fun p => ModuleCat.ofHom
            (Submodule.inclusion (p := S U p) (p' := S W p) (hmono hU p))
          comm' := fun i j hij => by
            obtain rfl : i + 1 = j := hij
            ext a
            exact (hC W i (Submodule.inclusion (hmono hU i) a)).trans (hC U i a).symm }
      extend_refl := fun U => by ext p a; rfl
      extend_trans := fun h h' => by ext p a; rfl
      mul := fun {U U' W} hU hU' h {p q r} hr => LinearMap.mk₂ R
        (fun (a : S U p) (b : S U' q) =>
          (⟨mul a.1 b.1, hr ▸ hmul hU hU' h p q a.1 a.2 b.1 b.2⟩ : S W r))
        (fun a a' b => Subtype.ext (hadd h p q a.1 a.2 a'.1 a'.2 b.1 b.2))
        (fun c a b => Subtype.ext (hsmul h p q c a.1 a.2 b.1 b.2))
        (fun a b b' => Subtype.ext (hadd' h p q a.1 a.2 b.1 b.2 b'.1 b'.2))
        (fun c a b => Subtype.ext (hsmul' h p q c a.1 a.2 b.1 b.2))
      one := ⟨one, hone⟩
      d_mul := fun {U U' W} hU hU' h {p q r} hr a b => by
        refine Subtype.ext ((hC W r _).trans ?_)
        refine (hleib h p q a.1 a.2 b.1 b.2).trans ?_
        rw [← hC U p a, ← hC U' q b]
        rfl
      extend_mul := by intros; rfl
      mul_extend := by intros; rfl
      mul_comm := fun {U U' W} hU hU' h {p q r} hr a b =>
        Subtype.ext (hcomm h p q a.1 a.2 b.1 b.2)
      mul_assoc := by
        intro U U' W S₁ S₂ T hU hU' hUU' hV' hW hVW hS hWT hSW hUT hS' hUS p q r pq qr t hpq hqr
          ht a b c
        exact Subtype.ext (hassoc hUU' hVW (hSW.mono_left hU) p q r a.1 a.2 b.1 b.2 c.1 c.2)
      one_mul := fun {U W} hU {p} a => Subtype.ext (hone_mul U p a.1 a.2) }
  exact ⟨F, fun U p => (S U p).subtype,
    ⟨fun U p => Subtype.val_injective, fun U p => Subtype.range_coe, fun {U W} hU p a => rfl,
      fun U p a => hC U p a, fun {U U' W} hU hU' h {p q r} hr a b => rfl, rfl⟩⟩
