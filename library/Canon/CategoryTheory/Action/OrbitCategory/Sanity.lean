import Canon.CategoryTheory.Action.OrbitCategory
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.ZMod.Basic

namespace CategoryTheory.OrbitCategory.Sanity

universe u

open CategoryTheory CategoryTheory.OrbitCategory

variable {G : Type u} [Group G]

/-! ### Objects: one for each subgroup, standing for the `G`-set `G/H` -/

/-- The object `G/H` is indexed by `H`. -/
theorem subgroup_of (H : Subgroup G) : subgroup (of H) = H :=
  rfl

/-- Every object is `G/H` for the subgroup `H` indexing it. -/
theorem of_subgroup (X : OrbitCategory G) : of (subgroup X) = X :=
  rfl

/-- Distinct subgroups give distinct objects. -/
theorem of_injective : Function.Injective (of : Subgroup G → OrbitCategory G) :=
  fun _ _ h => congrArg subgroup h

/-- The object `G/H` is the `G`-set of left cosets of `H`. -/
theorem toAction_obj_of (H : Subgroup G) :
    toAction.obj (of H) = Action.ofMulAction G (G ⧸ H) :=
  rfl

/-- The group acts on `G/H` by left multiplication: `g · xH = (gx)H`. -/
theorem toAction_obj_ρ (H : Subgroup G) (g x : G) :
    (toAction.obj (of H)).ρ g (QuotientGroup.mk x : G ⧸ H) = (QuotientGroup.mk (g * x) : G ⧸ H) :=
  rfl

/-! ### Morphisms: the `G`-maps, composed as functions -/

/-- Two morphisms with the same underlying `G`-map are equal. -/
theorem toAction_map_injective (X Y : OrbitCategory G) :
    Function.Injective (toAction.map : (X ⟶ Y) → (toAction.obj X ⟶ toAction.obj Y)) :=
  fun _ _ h => InducedCategory.hom_ext h

/-- Every `G`-map between two objects is a morphism of the orbit category. -/
theorem toAction_map_surjective (X Y : OrbitCategory G) :
    Function.Surjective (toAction.map : (X ⟶ Y) → (toAction.obj X ⟶ toAction.obj Y)) :=
  fun f => ⟨InducedCategory.homMk f, rfl⟩

/-- The underlying function `G/H → G/K` of a morphism of the orbit category. -/
def toFun {H K : Subgroup G} (φ : of H ⟶ of K) : G ⧸ H → G ⧸ K :=
  fun x => (toAction.map φ).hom x

/-- A morphism `G/H ⟶ G/K` is a `G`-map: `f(g · x) = g · f(x)`. -/
theorem toFun_smul {H K : Subgroup G} (φ : of H ⟶ of K) (g : G) (x : G ⧸ H) :
    toFun φ (g • x) = g • toFun φ x :=
  ConcreteCategory.congr_hom ((toAction.map φ).comm g) x

/-- A morphism is determined by its underlying function. -/
theorem toFun_injective {H K : Subgroup G} :
    Function.Injective (toFun : (of H ⟶ of K) → G ⧸ H → G ⧸ K) := fun φ ψ h => by
  apply toAction_map_injective
  apply Action.Hom.ext
  ext x
  exact congrFun h x

/-- The morphisms `G/H ⟶ G/K` are exactly the functions `f : G/H → G/K` with
`f(g · x) = g · f(x)` for all `g` and `x`. -/
theorem exists_toFun_eq_iff {H K : Subgroup G} (f : G ⧸ H → G ⧸ K) :
    (∃ φ : of H ⟶ of K, toFun φ = f) ↔ ∀ (g : G) (x : G ⧸ H), f (g • x) = g • f x := by
  constructor
  · rintro ⟨φ, rfl⟩ g x
    exact toFun_smul φ g x
  · intro hf
    exact ⟨InducedCategory.homMk
      { hom := TypeCat.ofHom f
        comm := fun g => by
          ext x
          exact hf g x }, rfl⟩

/-- Identities are the identity functions. -/
theorem toFun_id (H : Subgroup G) : toFun (𝟙 (of H)) = id :=
  rfl

/-- Composition is composition of functions. -/
theorem toFun_comp {H K L : Subgroup G} (φ : of H ⟶ of K) (ψ : of K ⟶ of L) :
    toFun (φ ≫ ψ) = toFun ψ ∘ toFun φ :=
  rfl

/-! ### The maps out of `G/H`: fixed points of `H` -/

/-- Every coset `gH` is `g · H`. -/
theorem mk_eq_smul (H : Subgroup G) (g : G) :
    (QuotientGroup.mk g : G ⧸ H) = g • (QuotientGroup.mk 1 : G ⧸ H) := by
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

/-- A `G`-map out of `G/H` is determined by the image of the coset `H`. -/
theorem toFun_mk_one_injective {H K : Subgroup G} :
    Function.Injective fun φ : of H ⟶ of K => toFun φ (QuotientGroup.mk 1) := by
  intro φ ψ h
  apply toFun_injective
  funext x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  rw [mk_eq_smul, toFun_smul, toFun_smul]
  exact congrArg _ h

/-- The images of the coset `H` under the `G`-maps `G/H → G/K` are the points of `G/K` fixed by
`H`: the maps `G/H → G/K` correspond to the `H`-fixed points of `G/K`. -/
theorem range_toFun_mk_one {H K : Subgroup G} :
    Set.range (fun φ : of H ⟶ of K => toFun φ (QuotientGroup.mk 1)) =
      {y : G ⧸ K | ∀ h ∈ H, h • y = y} := by
  ext y
  constructor
  · rintro ⟨φ, rfl⟩ h hh
    show h • toFun φ _ = _
    rw [← toFun_smul, ← mk_eq_smul]
    exact congrArg _ (QuotientGroup.eq.2 (by simpa using H.inv_mem hh))
  · intro hy
    have hwd : ∀ a b : G, QuotientGroup.leftRel H a b → a • y = b • y := by
      intro a b hab
      rw [QuotientGroup.leftRel_apply] at hab
      have h := hy _ hab
      rw [mul_smul, inv_smul_eq_iff] at h
      exact h.symm
    obtain ⟨φ, hφ⟩ := (exists_toFun_eq_iff (H := H) (K := K)
      (fun x => Quotient.liftOn' x (fun a => a • y) hwd)).2 (by
        intro g x
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
        exact mul_smul g a y)
    exact ⟨φ, by
      show toFun φ _ = y
      rw [hφ]
      exact one_smul G y⟩

/-- There is a `G`-map `G/H → G/K` exactly when a conjugate of `H` lies in `K`. -/
theorem nonempty_hom_iff (H K : Subgroup G) :
    Nonempty (of H ⟶ of K) ↔ ∃ γ : G, ∀ h ∈ H, γ⁻¹ * h * γ ∈ K := by
  have key : ∀ γ : G, (QuotientGroup.mk γ : G ⧸ K) ∈ {y : G ⧸ K | ∀ h ∈ H, h • y = y} ↔
      ∀ h ∈ H, γ⁻¹ * h * γ ∈ K := fun γ => by
    refine forall₂_congr fun h _ => ?_
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, eq_comm, QuotientGroup.eq, mul_assoc]
  constructor
  · rintro ⟨φ⟩
    have h : toFun φ (QuotientGroup.mk 1) ∈ {y : G ⧸ K | ∀ h ∈ H, h • y = y} := by
      rw [← range_toFun_mk_one]
      exact ⟨φ, rfl⟩
    obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective (toFun φ (QuotientGroup.mk 1))
    rw [← hγ] at h
    exact ⟨γ, (key γ).1 h⟩
  · rintro ⟨γ, hγ⟩
    have h := (key γ).2 hγ
    rw [← range_toFun_mk_one] at h
    obtain ⟨φ, -⟩ := h
    exact ⟨φ⟩

/-- A subgroup `H` of `K` gives the projection `G/H → G/K`. -/
theorem nonempty_hom_of_le {H K : Subgroup G} (h : H ≤ K) : Nonempty (of H ⟶ of K) :=
  (nonempty_hom_iff H K).2 ⟨1, fun x hx => by simpa using h hx⟩

/-- Something that is not a morphism: for a nontrivial group there is no `G`-map from the point
`G/G` to `G/1 = G`, since `G` acts on itself without fixed points. -/
theorem isEmpty_hom_top_bot [Nontrivial G] : IsEmpty (of (⊤ : Subgroup G) ⟶ of ⊥) := by
  rw [← not_nonempty_iff, nonempty_hom_iff]
  rintro ⟨γ, hγ⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have h := hγ (γ * g * γ⁻¹) (Subgroup.mem_top _)
  rw [Subgroup.mem_bot] at h
  apply hg
  simpa [mul_assoc] using h

/-- The object `G/G` is a point: every object has exactly one map to it. -/
theorem nonempty_unique_hom_top (X : OrbitCategory G) : Nonempty (Unique (X ⟶ of ⊤)) := by
  obtain ⟨φ⟩ := nonempty_hom_of_le (le_top : subgroup X ≤ ⊤)
  exact ⟨⟨⟨φ⟩, fun ψ => toFun_injective (H := subgroup X) (funext fun x =>
    (QuotientGroup.subsingleton_quotient_top (G := G)).elim _ _)⟩⟩

/-- The endomorphisms of `G/1 = G` are the right translations, one for each element of `G`. -/
theorem card_end_bot : Nat.card (of (⊥ : Subgroup G) ⟶ of ⊥) = Nat.card G := by
  have hsurj : Function.Surjective fun φ : of (⊥ : Subgroup G) ⟶ of ⊥ =>
      toFun φ (QuotientGroup.mk 1) := fun y => by
    have h : y ∈ {y : G ⧸ (⊥ : Subgroup G) | ∀ h ∈ (⊥ : Subgroup G), h • y = y} :=
      fun h hh => by rw [Subgroup.mem_bot.1 hh, one_smul]
    rwa [← range_toFun_mk_one] at h
  rw [Nat.card_congr (Equiv.ofBijective _ ⟨toFun_mk_one_injective, hsurj⟩)]
  exact Nat.card_congr (QuotientGroup.quotientBot (G := G)).toEquiv

/-- Example: in the orbit category of the group with two elements, the object `G/1` has exactly
two endomorphisms. -/
theorem card_end_bot_two :
    Nat.card (of (⊥ : Subgroup (Multiplicative (ZMod 2))) ⟶ of ⊥) = 2 := by
  rw [card_end_bot, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

end CategoryTheory.OrbitCategory.Sanity
