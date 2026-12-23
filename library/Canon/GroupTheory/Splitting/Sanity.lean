import Canon.GroupTheory.Splitting
import Canon.Lemmas.GroupTheory.Splitting
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.Group.PUnit
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests for splittings of a group

Real splittings: an amalgamated product of two groups along a common proper subgroup splits over
that subgroup, and so does every group isomorphic to it; an HNN extension splits over its
associated subgroup; the free product of two groups of order two splits over the trivial
subgroup; the integers split over the trivial subgroup. Splittings in a group and isomorphisms
with Mathlib's amalgamated products and HNN extensions are the same thing.

Failures and values: a group that splits is infinite, so no finite group splits; no group splits
over itself; the integers split over the trivial subgroup only.

Properties: in an amalgam the two factors generate the group and differ from the amalgamated
subgroup; in an HNN extension the base is a proper subgroup, the stable letter lies outside it
and the group maps onto the integers; splittings are carried along isomorphisms.
-/

namespace Group

namespace SplitsOverSanity

universe u

variable {G : Type u} [Group G]

/-- The canonical homomorphism from the amalgam of a family of subgroups is the inclusion on
each factor. -/
theorem amalgamHom_of {ι : Type*} (K : ι → Subgroup G) (i : ι) (x : K i) :
    amalgamHom K (Monoid.PushoutI.of i x) = x :=
  Monoid.PushoutI.lift_subtype_of K i x

/-- The image of the canonical homomorphism from the amalgam of a nonempty family of subgroups is
the subgroup that the family generates. -/
theorem range_amalgamHom {ι : Type*} [Nonempty ι] (K : ι → Subgroup G) :
    (amalgamHom K).range = ⨆ i, K i := by
  apply le_antisymm (Monoid.PushoutI.range_le_iSup K _ (amalgamHom_of K))
  rw [iSup_le_iff]
  intro i x hx
  exact ⟨Monoid.PushoutI.of i ⟨x, hx⟩, amalgamHom_of K i ⟨x, hx⟩⟩

/-- A group isomorphic to the amalgamated product of two groups along a common subgroup, proper
in both, splits over the image of that subgroup. -/
theorem splitsOver_of_mulEquiv_pushoutI {H : Type*} {Gs : Bool → Type*} [Group H]
    [∀ i, Group (Gs i)] (φ : ∀ i, H →* Gs i) (hφ : ∀ i, Function.Injective (φ i))
    (hφ' : ∀ i, ¬Function.Surjective (φ i)) (e : Monoid.PushoutI φ ≃* G) :
    SplitsOver ((Monoid.PushoutI.base φ).range.map (e : Monoid.PushoutI φ →* G)) :=
  Or.inl (Monoid.PushoutI.exists_subgroups_of_mulEquiv hφ hφ' e)

/-- The amalgamated product of two groups along a common subgroup, proper in both, splits over
that subgroup. -/
theorem splitsOver_pushoutI {H : Type*} {Gs : Bool → Type*} [Group H]
    [∀ i, Group (Gs i)] (φ : ∀ i, H →* Gs i) (hφ : ∀ i, Function.Injective (φ i))
    (hφ' : ∀ i, ¬Function.Surjective (φ i)) :
    SplitsOver (Monoid.PushoutI.base φ).range := by
  have h := splitsOver_of_mulEquiv_pushoutI φ hφ hφ' (MulEquiv.refl _)
  rwa [show ((MulEquiv.refl (Monoid.PushoutI φ) : Monoid.PushoutI φ ≃* Monoid.PushoutI φ) :
    Monoid.PushoutI φ →* Monoid.PushoutI φ) = MonoidHom.id _ from rfl, Subgroup.map_id] at h

/-- A group isomorphic to an HNN extension splits over the image of the associated subgroup. -/
theorem splitsOver_of_mulEquiv_hnnExtension {H : Type*} [Group H] (A B : Subgroup H)
    (φ : A ≃* B) (e : HNNExtension H A B φ ≃* G) :
    SplitsOver ((A.map HNNExtension.of).map (e : HNNExtension H A B φ →* G)) :=
  Or.inr (HNNExtension.exists_subgroup_of_mulEquiv e)

/-- An HNN extension splits over its associated subgroup. -/
theorem splitsOver_hnnExtension {H : Type*} [Group H] (A B : Subgroup H) (φ : A ≃* B) :
    SplitsOver (A.map (HNNExtension.of : H →* HNNExtension H A B φ)) := by
  have h := splitsOver_of_mulEquiv_hnnExtension A B φ (MulEquiv.refl _)
  rwa [show ((MulEquiv.refl (HNNExtension H A B φ) : HNNExtension H A B φ ≃* HNNExtension H A B φ) :
    HNNExtension H A B φ →* HNNExtension H A B φ) = MonoidHom.id _ from rfl, Subgroup.map_id] at h

/-- The canonical homomorphism from the amalgam of a nonempty family of subgroups is the
inclusion on the amalgamated subgroup. -/
theorem amalgamHom_base {ι : Type*} [Nonempty ι] (K : ι → Subgroup G)
    (x : (⨅ i, K i : Subgroup G)) : amalgamHom K (Monoid.PushoutI.base _ x) = x :=
  Monoid.PushoutI.apply_base_of_apply_of K _ (amalgamHom_of K) x

/-- When a group is the amalgam of two subgroups, the two subgroups generate it. -/
theorem sup_eq_top_of_surjective_amalgamHom (K : Bool → Subgroup G)
    (h : Function.Surjective (amalgamHom K)) : K true ⊔ K false = ⊤ :=
  Monoid.PushoutI.sup_eq_top_of_surjective K _ (amalgamHom_of K) h

/-- When a group is the amalgam of two proper subgroups, neither of them is contained in the
other. -/
theorem not_le_of_surjective_amalgamHom (K : Bool → Subgroup G)
    (h : Function.Surjective (amalgamHom K)) (h1 : K true ≠ ⊤) (h2 : K false ≠ ⊤) :
    ¬K true ≤ K false ∧ ¬K false ≤ K true := by
  have h3 := sup_eq_top_of_surjective_amalgamHom K h
  exact ⟨fun h4 => h2 (by rw [← h3, sup_eq_right.mpr h4]),
    fun h4 => h1 (by rw [← h3, sup_eq_left.mpr h4])⟩

/-- The amalgam clause in its usual form: a group that is the amalgam of two subgroups `A` and
`B` along `C = A ∩ B` is split by it exactly when `A ≠ C` and `B ≠ C`; this is the same as both
factors being proper subgroups. -/
theorem ne_top_iff_ne_iInf (K : Bool → Subgroup G) (h : Function.Surjective (amalgamHom K)) :
    (K true ≠ ⊤ ∧ K false ≠ ⊤) ↔ (K true ≠ ⨅ i, K i) ∧ (K false ≠ ⨅ i, K i) := by
  rw [iInf_bool_eq]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := not_le_of_surjective_amalgamHom K h h1 h2
    exact ⟨fun h5 => h3 (h5 ▸ inf_le_right), fun h5 => h4 (h5 ▸ inf_le_left)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h5 => h2 (by rw [h5, top_inf_eq]), fun h5 => h1 (by rw [h5, inf_top_eq])⟩

/-- Splittings are the same as isomorphisms with Mathlib's amalgamated products and HNN
extensions: `G` splits over `C` exactly when `G` is isomorphic either to an amalgamated product of
two groups along a common subgroup that is proper in both, or to an HNN extension, by an
isomorphism that carries the amalgamated, respectively the associated, subgroup onto `C`. -/
theorem splitsOver_iff_exists_mulEquiv (C : Subgroup G) :
    SplitsOver C ↔
      (∃ (H : Type u) (_ : Group H) (Gs : Bool → Type u) (_ : ∀ i, Group (Gs i))
        (φ : ∀ i, H →* Gs i) (e : Monoid.PushoutI φ ≃* G),
          (∀ i, Function.Injective (φ i)) ∧ (∀ i, ¬Function.Surjective (φ i)) ∧
            (Monoid.PushoutI.base φ).range.map (e : Monoid.PushoutI φ →* G) = C) ∨
        ∃ (H : Type u) (_ : Group H) (A B : Subgroup H) (φ : A ≃* B)
          (e : HNNExtension H A B φ ≃* G),
            (A.map HNNExtension.of).map (e : HNNExtension H A B φ →* G) = C := by
  constructor
  · rintro (⟨K, h1, h2, h3, hb⟩ | ⟨H, A, B, φ, t, ht, h3, hb⟩)
    · left
      refine ⟨(⨅ i, K i : Subgroup G), inferInstance, fun i => K i, inferInstance,
        fun i => Subgroup.inclusion (iInf_le K i), MulEquiv.ofBijective (amalgamHom K) hb,
        fun i => Subgroup.inclusion_injective _, ?_, ?_⟩
      · obtain ⟨h4, h5⟩ := not_le_of_surjective_amalgamHom K hb.2 h1 h2
        have h6 : ∀ i j : Bool, ¬K i ≤ K j →
            ¬Function.Surjective (Subgroup.inclusion (iInf_le K i)) := by
          intro i j hij hs
          apply hij
          intro x hx
          obtain ⟨y, hy⟩ := hs ⟨x, hx⟩
          have h7 : (y : G) = x := congrArg Subtype.val hy
          exact h7 ▸ (iInf_le K j) y.2
        intro i
        cases i
        · exact h6 false true h5
        · exact h6 true false h4
      · rw [← h3]
        ext x
        simp only [Subgroup.mem_map, MonoidHom.mem_range, exists_exists_eq_and]
        constructor
        · rintro ⟨y, rfl⟩
          change amalgamHom K (Monoid.PushoutI.base _ y) ∈ _
          rw [amalgamHom_base]
          exact y.2
        · intro hx
          exact ⟨⟨x, hx⟩, amalgamHom_base K ⟨x, hx⟩⟩
    · right
      refine ⟨H, inferInstance, A, B, φ, MulEquiv.ofBijective _ hb, ?_⟩
      rw [← h3, Subgroup.map_map]
      congr 1
  · rintro (⟨H, _, Gs, _, φ, e, h1, h2, rfl⟩ | ⟨H, _, A, B, φ, e, rfl⟩)
    · exact splitsOver_of_mulEquiv_pushoutI φ h1 h2 e
    · exact splitsOver_of_mulEquiv_hnnExtension A B φ e

/-- Splittings are carried along isomorphisms of groups. -/
theorem splitsOver_map_mulEquiv {G' : Type u} [Group G'] (e : G ≃* G') {C : Subgroup G}
    (h : SplitsOver C) : SplitsOver (C.map (e : G →* G')) := by
  rw [splitsOver_iff_exists_mulEquiv] at h ⊢
  rcases h with ⟨H, _, Gs, _, φ, e', h1, h2, rfl⟩ | ⟨H, _, A, B, φ, e', rfl⟩
  · exact Or.inl ⟨H, inferInstance, Gs, inferInstance, φ, e'.trans e, h1, h2, by
      rw [Subgroup.map_map]; rfl⟩
  · exact Or.inr ⟨H, inferInstance, A, B, φ, e'.trans e, by
      simp only [Subgroup.map_map]; rfl⟩

/-- The amalgamated product of two nontrivial groups along a trivial group, that is their free
product, splits over the trivial subgroup. -/
theorem splitsOver_bot_pushoutI_of_subsingleton {H : Type*} {Gs : Bool → Type*} [Group H]
    [Subsingleton H] [∀ i, Group (Gs i)] (hG : ∀ i, Nontrivial (Gs i)) (φ : ∀ i, H →* Gs i)
    (C : Subgroup (Monoid.PushoutI φ)) (hC : C = ⊥) : SplitsOver C := by
  have h1 : (Monoid.PushoutI.base φ).range = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    rintro _ ⟨h, rfl⟩
    rw [Subsingleton.elim h 1, map_one]
  rw [hC, ← h1]
  refine splitsOver_pushoutI φ (fun i => Function.injective_of_subsingleton _) (fun i hs => ?_)
  obtain ⟨x, hx⟩ := exists_ne (1 : Gs i)
  obtain ⟨h, rfl⟩ := hs x
  exact hx (by rw [Subsingleton.elim h 1, map_one])

/-- The infinite dihedral group, the free product of two groups of order two, splits over the
trivial subgroup. -/
theorem splitsOver_bot_dihedral
    (C : Subgroup (Monoid.PushoutI (fun _ : Bool => (1 : PUnit →* Multiplicative (ZMod 2)))))
    (hC : C = ⊥) : SplitsOver C :=
  splitsOver_bot_pushoutI_of_subsingleton
    (fun _ => ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩) _ C hC

/-- A group that splits over a subgroup has an element of infinite order. -/
theorem exists_orderOf_eq_zero_of_splitsOver {C : Subgroup G} (h : SplitsOver C) :
    ∃ g : G, orderOf g = 0 := by
  rcases h with ⟨K, h1, h2, -, hb⟩ | ⟨H, A, B, φ, t, ht, -, hb⟩
  · exact Monoid.PushoutI.exists_orderOf_eq_zero_of_bijective K _ (amalgamHom_of K) hb h1 h2
  · obtain ⟨f, hf, -⟩ := HNNExtension.exists_hom_int_of_bijective _ hb
    rw [HNNExtension.lift_t] at hf
    exact ⟨t, HNNExtension.orderOf_eq_zero_of_apply_eq_ofAdd_one f hf⟩

/-- A group that splits over a subgroup is infinite. -/
theorem infinite_of_splitsOver {C : Subgroup G} (h : SplitsOver C) : Infinite G := by
  obtain ⟨g, hg⟩ := exists_orderOf_eq_zero_of_splitsOver h
  rw [← not_finite_iff_infinite]
  intro hfin
  exact (orderOf_pos g).ne' hg

/-- A finite group does not split over any subgroup. -/
theorem not_splitsOver_of_finite [Finite G] (C : Subgroup G) : ¬SplitsOver C :=
  fun h => not_finite_iff_infinite.mpr (infinite_of_splitsOver h) inferInstance

/-- The trivial group does not split. -/
theorem not_splitsOver_punit (C : Subgroup PUnit) : ¬SplitsOver C :=
  not_splitsOver_of_finite C

/-- The group with two elements does not split. -/
theorem not_splitsOver_zmod_two (C : Subgroup (Multiplicative (ZMod 2))) : ¬SplitsOver C :=
  not_splitsOver_of_finite C

/-- The Klein four-group does not split. -/
theorem not_splitsOver_klein
    (C : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) : ¬SplitsOver C :=
  not_splitsOver_of_finite C

/-- The symmetric group on three letters does not split. -/
theorem not_splitsOver_perm_three (C : Subgroup (Equiv.Perm (Fin 3))) : ¬SplitsOver C :=
  not_splitsOver_of_finite C

/-- A group that splits is not trivial. -/
theorem nontrivial_of_splitsOver {C : Subgroup G} (h : SplitsOver C) : Nontrivial G :=
  haveI := infinite_of_splitsOver h
  inferInstance

/-- When a group is the HNN extension of a subgroup `H` with stable letter `t`, the letter `t` is
not in `H`, so that `H` is a proper subgroup. -/
theorem notMem_and_ne_top_of_bijective_lift (H : Subgroup G) (A B : Subgroup H) (φ : A ≃* B)
    (t : G) (ht : ∀ a : A, t * H.subtype (a : H) = H.subtype (φ a : H) * t)
    (hb : Function.Bijective (HNNExtension.lift H.subtype t ht)) : t ∉ H ∧ H ≠ ⊤ := by
  have h1 := HNNExtension.notMem_of_injective_lift H A B φ t ht hb.1
  exact ⟨h1, fun h => h1 (h ▸ Subgroup.mem_top t)⟩

/-- A group does not split over a subgroup that is the whole group. -/
theorem ne_top_of_splitsOver {C : Subgroup G} (h : SplitsOver C) : C ≠ ⊤ := by
  rcases h with ⟨K, h1, -, h3, -⟩ | ⟨H, A, B, φ, t, ht, h3, hb⟩
  · intro h4
    apply h1
    rw [eq_top_iff, ← h4, ← h3]
    exact iInf_le K true
  · intro h4
    apply (notMem_and_ne_top_of_bijective_lift H A B φ t ht hb).2
    rw [eq_top_iff, ← h4, ← h3]
    rintro _ ⟨a, -, rfl⟩
    exact a.2

/-- No group splits over itself. -/
theorem not_splitsOver_top : ¬SplitsOver (⊤ : Subgroup G) :=
  fun h => ne_top_of_splitsOver h rfl

/-- A commutative group that splits is an HNN extension, and so maps onto the integers. -/
theorem exists_surjective_hom_int_of_splitsOver_of_comm {C : Subgroup G} (h : SplitsOver C)
    (hc : ∀ a b : G, a * b = b * a) : ∃ f : G →* Multiplicative ℤ, Function.Surjective f := by
  rcases h with ⟨K, h1, h2, -, hb⟩ | ⟨H, A, B, φ, t, ht, -, hb⟩
  · obtain ⟨a, b, hab⟩ :=
      Monoid.PushoutI.exists_mul_ne_mul_of_bijective K _ (amalgamHom_of K) hb h1 h2
    exact absurd (hc a b) hab
  · exact HNNExtension.exists_surjective_hom_int_of_bijective _ hb

/-- The integers split over the trivial subgroup, being the HNN extension of the trivial group,
and over no other subgroup. -/
theorem splitsOver_int_iff (C : Subgroup (Multiplicative ℤ)) : SplitsOver C ↔ C = ⊥ := by
  constructor
  · rintro (⟨K, h1, h2, -, hb⟩ | ⟨H, A, B, φ, t, ht, h3, hb⟩)
    · obtain ⟨a, b, hab⟩ :=
        Monoid.PushoutI.exists_mul_ne_mul_of_bijective K _ (amalgamHom_of K) hb h1 h2
      exact absurd (mul_comm a b) hab
    · obtain ⟨f, hf, hf'⟩ := HNNExtension.exists_hom_int_of_bijective _ hb
      rw [HNNExtension.lift_t] at hf
      rw [← h3, Subgroup.eq_bot_iff_forall]
      rintro _ ⟨a, -, rfl⟩
      have h4 := hf' a
      rw [HNNExtension.lift_of] at h4
      exact HNNExtension.eq_one_of_hom_int f hf h4
  · rintro rfl
    refine Or.inr ⟨⊥, ⊥, ⊥, MulEquiv.refl _, Multiplicative.ofAdd 1, fun a => mul_comm _ _,
      Subgroup.map_bot _, ?_⟩
    apply HNNExtension.bijective_lift_of_subsingleton
    · intro k hk
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one] at hk
      exact Multiplicative.ofAdd.injective hk
    · intro g
      exact ⟨Multiplicative.toAdd g, by rw [← ofAdd_zsmul, smul_eq_mul, mul_one]; rfl⟩

/-- The notion in its usual wording: `G` splits over `C` exactly when `G` is the amalgam of two
subgroups with intersection `C`, both different from `C`, or the HNN extension of a subgroup with
first associated subgroup `C`; in the second case the base is a proper subgroup and the stable
letter lies outside it. -/
theorem splitsOver_iff_nontrivial (C : Subgroup G) :
    SplitsOver C ↔
      (∃ K : Bool → Subgroup G, K true ≠ C ∧ K false ≠ C ∧ ⨅ i, K i = C ∧
        Function.Bijective (amalgamHom K)) ∨
      ∃ (H : Subgroup G) (A B : Subgroup H) (φ : A ≃* B) (t : G)
        (ht : ∀ a : A, t * H.subtype (a : H) = H.subtype (φ a : H) * t),
        H ≠ ⊤ ∧ t ∉ H ∧ A.map H.subtype = C ∧
          Function.Bijective (HNNExtension.lift H.subtype t ht) := by
  constructor
  · rintro (⟨K, h1, h2, h3, hb⟩ | ⟨H, A, B, φ, t, ht, h3, hb⟩)
    · obtain ⟨h4, h5⟩ := (ne_top_iff_ne_iInf K hb.2).mp ⟨h1, h2⟩
      exact Or.inl ⟨K, h3 ▸ h4, h3 ▸ h5, h3, hb⟩
    · obtain ⟨h4, h5⟩ := notMem_and_ne_top_of_bijective_lift H A B φ t ht hb
      exact Or.inr ⟨H, A, B, φ, t, ht, h5, h4, h3, hb⟩
  · rintro (⟨K, h1, h2, h3, hb⟩ | ⟨H, A, B, φ, t, ht, -, -, h3, hb⟩)
    · obtain ⟨h4, h5⟩ := (ne_top_iff_ne_iInf K hb.2).mpr ⟨h3 ▸ h1, h3 ▸ h2⟩
      exact Or.inl ⟨K, h4, h5, h3, hb⟩
    · exact Or.inr ⟨H, A, B, φ, t, ht, h3, hb⟩

/-- The free abelian group of rank two, the group of the torus, splits over a direct factor: it
is the HNN extension of that factor along its identity. -/
theorem splitsOver_range_inl_int_prod_int :
    SplitsOver (MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℤ)).range := by
  have hx : ∀ a : (⊤ : Subgroup (Multiplicative ℤ)),
      ((1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ℤ)) *
        MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℤ) ↑a =
      MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℤ)
        (MulEquiv.refl (⊤ : Subgroup (Multiplicative ℤ)) a : Multiplicative ℤ) *
          ((1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ℤ)) := fun a => mul_comm _ _
  have h := splitsOver_of_mulEquiv_hnnExtension ⊤ ⊤ (MulEquiv.refl _)
    (MulEquiv.ofBijective _ (HNNExtension.bijective_lift_inl_prod hx))
  have h1 : ((⊤ : Subgroup (Multiplicative ℤ)).map HNNExtension.of).map
      ((MulEquiv.ofBijective _ (HNNExtension.bijective_lift_inl_prod hx) :
        HNNExtension (Multiplicative ℤ) ⊤ ⊤ (MulEquiv.refl _) ≃* _) :
        HNNExtension (Multiplicative ℤ) ⊤ ⊤ (MulEquiv.refl _) →* _) =
      (MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℤ)).range := by
    rw [Subgroup.map_map, ← MonoidHom.range_eq_map]
    congr 1
  rwa [h1] at h

/-- The amalgam of two Klein four-groups along a common subgroup of order two splits over that
subgroup. -/
theorem splitsOver_double_klein :
    SplitsOver (Monoid.PushoutI.base (fun _ : Bool =>
      MonoidHom.inl (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)))).range := by
  refine splitsOver_pushoutI _ (fun _ a b hab => congrArg Prod.fst hab) (fun _ hs => ?_)
  obtain ⟨x, hx⟩ := hs (1, Multiplicative.ofAdd 1)
  have h1 : (1 : Multiplicative (ZMod 2)) = Multiplicative.ofAdd 1 := congrArg Prod.snd hx
  exact absurd h1 (by decide)

end SplitsOverSanity

end Group
