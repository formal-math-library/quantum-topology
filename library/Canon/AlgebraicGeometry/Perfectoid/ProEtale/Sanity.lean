import Canon.AlgebraicGeometry.Perfectoid.ProEtale
import Canon.Models.SpaFieldDoubled

open CategoryTheory TopologicalSpace Opposite Topology
universe u v w

namespace CategoryTheory.PresheafOfGroups.ProEtaleSanity
variable {C : Type v} [Category.{w} C] {G : Cᵒᵖ ⥤ GrpCat.{u}}

/-- An action of `G` on `F` is a `MulAction` of `G(U)` on `F(U)` for each `U`. -/
theorem nonempty_mulAction {F : Cᵒᵖ ⥤ Type u} (a : Action G F) (U : Cᵒᵖ) :
    Nonempty (MulAction (G.obj U) (F.obj U)) :=
  ⟨{ smul := a.smul U, one_smul := a.one_smul U, mul_smul := a.mul_smul U }⟩

/-- Every presheaf of groups acts trivially on every presheaf. -/
theorem nonempty_action_trivial (F : Cᵒᵖ ⥤ Type u) : Nonempty (Action G F) :=
  ⟨{ smul := fun _ _ x => x, one_smul := fun _ _ => rfl, mul_smul := fun _ _ _ _ => rfl,
     map_smul := fun _ _ _ => rfl }⟩

/-- The presheaf `F × G`. -/
def prodPresheaf (F : Cᵒᵖ ⥤ Type u) (G : Cᵒᵖ ⥤ GrpCat.{u}) : Cᵒᵖ ⥤ Type u where
  obj U := F.obj U × G.obj U
  map φ := TypeCat.ofHom fun x => (F.map φ x.1, G.map φ x.2)

/-- The projection `F × G → F`. -/
def prodFst (F : Cᵒᵖ ⥤ Type u) (G : Cᵒᵖ ⥤ GrpCat.{u}) : prodPresheaf F G ⟶ F where
  app U := TypeCat.ofHom fun x => x.1

/-- The trivial torsor `F × G → F` is a torsor for every topology. -/
theorem nonempty_torsor_prod (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type u) :
    Nonempty (Torsor J G (prodFst F G)) :=
  ⟨{ smul := fun _ g x => (x.1, g * x.2)
     one_smul := fun _ _ => Prod.ext rfl (one_mul _)
     mul_smul := fun _ _ _ _ => Prod.ext rfl (mul_assoc _ _ _)
     map_smul := fun φ g x => Prod.ext rfl (map_mul (G.map φ).hom g x.2)
     π_smul := fun _ _ _ => rfl
     existsUnique_smul := fun _ x y hxy => ⟨y.2 * x.2⁻¹, Prod.ext hxy (inv_mul_cancel_right _ _),
       fun _ hg' => eq_mul_inv_of_mul_eq (congrArg _root_.Prod.snd hg')⟩
     isLocallySurjective := ⟨fun {U} s => J.superset_covering
       (fun V i _ => ⟨(F.map i.op s, 1), rfl⟩) (J.top_mem U)⟩ }⟩

/-- A trivial action on `F` over `F` is a torsor only for trivial groups (freeness). -/
theorem torsor_id_subsingleton {J : GrothendieckTopology C} {F : Cᵒᵖ ⥤ Type u}
    (t : Torsor J G (𝟙 F)) (ht : ∀ U g x, t.smul U g x = x) (U : Cᵒᵖ) (x : F.obj U) :
    Subsingleton (G.obj U) :=
  ⟨fun g g' => (t.existsUnique_smul U x x rfl).unique (ht U g x) (ht U g' x)⟩

/-- An empty presheaf over a presheaf with a section carries no torsor structure for the trivial
topology (local surjectivity). -/
theorem isEmpty_torsor_bot {F' F : Cᵒᵖ ⥤ Type u} (π : F' ⟶ F) (U : C) (s : F.obj (op U))
    (h : ∀ V : C, IsEmpty (F'.obj (op V))) : IsEmpty (Torsor (⊥ : GrothendieckTopology C) G π) :=
  ⟨fun t => by
    have h1 := t.isLocallySurjective.imageSieve_mem s
    rw [GrothendieckTopology.bot_covering] at h1
    have h2 : (Presheaf.imageSieve π s).arrows (𝟙 U) := by rw [h1]; trivial
    obtain ⟨x, -⟩ := h2
    exact (h U).false x⟩

/-- The group `ℤ/2`, written multiplicatively. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- The constant presheaf of groups `ℤ/2` on the one-object category. -/
abbrev z2Presheaf : (Discrete PUnit.{1})ᵒᵖ ⥤ GrpCat.{0} :=
  (Functor.const _).obj (GrpCat.of Z2)

/-- The point presheaf on the one-object category. -/
abbrev ptPresheaf : (Discrete PUnit.{1})ᵒᵖ ⥤ Type :=
  (Functor.const _).obj PUnit

/-- `ℤ/2` acting on itself by left translation, as an action of the constant presheaf of groups
`ℤ/2` on its underlying presheaf of sets over the one-object category.
Catalogue: nt-def-g-torsor-2. -/
def z2Action : Action z2Presheaf (z2Presheaf ⋙ forget GrpCat) where
  smul _ (g x : Z2) := g * x
  one_smul _ (x : Z2) := one_mul x
  mul_smul _ (g h x : Z2) := mul_assoc g h x
  map_smul _ _ _ := rfl

/-- The trivial `ℤ/2`-torsor `pt × ℤ/2 → pt` over the one-object category with the bottom
topology, where local surjectivity is plain surjectivity; `ℤ/2` translates the second factor.
Catalogue: nt-def-g-torsor-2. -/
def z2Torsor : Torsor (⊥ : GrothendieckTopology (Discrete PUnit.{1})) z2Presheaf
    (prodFst ptPresheaf z2Presheaf) where
  smul _ g x := (x.1, g * x.2)
  one_smul _ _ := Prod.ext rfl (one_mul _)
  mul_smul _ _ _ _ := Prod.ext rfl (mul_assoc _ _ _)
  map_smul φ g x := Prod.ext rfl (map_mul (z2Presheaf.map φ).hom g x.2)
  π_smul _ _ _ := rfl
  existsUnique_smul _ x y hxy := ⟨y.2 * x.2⁻¹, Prod.ext hxy (inv_mul_cancel_right _ _),
    fun _ hg' => eq_mul_inv_of_mul_eq (congrArg _root_.Prod.snd hg')⟩
  isLocallySurjective := ⟨fun {U} s => GrothendieckTopology.superset_covering _
    (fun _ i _ => ⟨(ptPresheaf.map i.op s, 1), rfl⟩) (GrothendieckTopology.top_mem _ U)⟩

/-- The translation action of `ℤ/2` on itself is not the trivial action: the generator moves `1`.
Catalogue: nt-def-g-torsor-2. -/
theorem z2Action_moves : ∃ (U : (Discrete PUnit.{1})ᵒᵖ) (g x : Z2),
    z2Action.smul U g x ≠ x :=
  ⟨op ⟨PUnit.unit⟩, Multiplicative.ofAdd 1, 1, by
    show Multiplicative.ofAdd (1 : ZMod 2) * 1 ≠ 1
    decide⟩

/-- The torsor `z2Torsor` has a fibre on which two distinct elements of `ℤ/2` act differently:
the generator does not fix the point `(pt, 1)`.
Catalogue: nt-def-g-torsor-2. -/
theorem z2Torsor_moves : ∃ (U : (Discrete PUnit.{1})ᵒᵖ) (g : Z2) (x : PUnit × Z2),
    z2Torsor.smul U g x ≠ x :=
  ⟨op ⟨PUnit.unit⟩, Multiplicative.ofAdd 1, (PUnit.unit, 1), fun h => by
    have h2 := congrArg _root_.Prod.snd h
    revert h2
    show Multiplicative.ofAdd (1 : ZMod 2) * 1 ≠ 1
    decide⟩

/-- Refusal: with `ℤ/2` acting trivially on the point, `𝟙 : pt → pt` is no `ℤ/2`-torsor (an
action that is only required to be transitive on fibres would admit it).
Catalogue: nt-def-g-torsor-2. -/
theorem isEmpty_z2Torsor_id :
    IsEmpty (Torsor (⊥ : GrothendieckTopology (Discrete PUnit.{1})) z2Presheaf (𝟙 ptPresheaf)) :=
  ⟨fun t => by
    have h := torsor_id_subsingleton t (fun _ _ _ => rfl) (op ⟨PUnit.unit⟩) PUnit.unit
    exact absurd (h.elim (Multiplicative.ofAdd (1 : ZMod 2)) 1)
      (show Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Z2) by decide)⟩

end CategoryTheory.PresheafOfGroups.ProEtaleSanity

namespace AlgebraicGeometry.PreAdicSpace.ProEtaleSanity

/-- A perfectoid Tate ring for `p = 1` is the zero ring: `1 = ϖ c` with `ϖ` topologically
nilpotent and `c` power-bounded puts `1` in every neighbourhood of `0`. -/
theorem subsingleton_of_isPerfectoidTateRing_one {A : Type u} [CommRing A] [TopologicalSpace A]
    (h : IsPerfectoidTateRing A 1) : Subsingleton A := by
  obtain ⟨-, -, hT2, -, ϖ, ⟨-, hϖ⟩, ⟨c, hc, hpc⟩, -⟩ := h
  have h1 : ϖ * c = 1 := by
    rw [Nat.cast_one, pow_one] at hpc
    exact hpc.symm
  have hmem : ∀ U ∈ 𝓝 (0 : A), (1 : A) ∈ U := fun U hU => by
    obtain ⟨V, hV, hVU⟩ := hc U hU
    have hev : ∀ᶠ n in Filter.atTop, ϖ ^ n ∈ V := hϖ hV
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
    have := hVU _ (hN N le_rfl) _ ⟨N, rfl⟩
    rwa [← mul_pow, h1, one_pow] at this
  have h10 : (1 : A) = 0 := by
    by_contra hne
    obtain ⟨u', v, -, hv, hu1, hv0, huv⟩ := t2_separation hne
    exact Set.disjoint_left.1 huv hu1 (hmem v (hv.mem_nhds hv0))
  exact subsingleton_of_zero_eq_one h10.symm

end AlgebraicGeometry.PreAdicSpace.ProEtaleSanity
