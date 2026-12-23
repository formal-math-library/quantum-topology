import Canon.CategoryTheory.Monoidal.Fusion.Theory
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.Data.Int.Order.Units
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.CategoryTheory.Pi.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Canon.CategoryTheory.Linear.LocallyPresentable

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.FusionTheorySanity

/-- The identity functor of any category is faithful. -/
theorem id_faithful (C : Type u) [Category.{v} C] : (𝟭 C).Faithful := inferInstance

/-- qt-def-faithful-functor, agreement: Mathlib's `Faithful` is Kitaev's notion: for all objects
`X` and `Y`, distinct morphisms `X ⟶ Y` have distinct images under `F`. -/
theorem faithful_iff_injective {A B : Type*} [Category A] [Category B] (F : A ⥤ B) :
    F.Faithful ↔ ∀ X Y : A, Function.Injective (F.map : (X ⟶ Y) → _) :=
  ⟨fun _ _ _ => F.map_injective, fun h => ⟨fun {X Y} => h X Y⟩⟩

/-- qt-def-isomorphism-category-theory, agreement: `IsIso f` is Kitaev's definition, a morphism
`f⁻¹` with `f⁻¹ f = id` and `f f⁻¹ = id`. -/
theorem isIso_iff_exists_inverse {A : Type*} [Category A] {X Y : A} (f : X ⟶ Y) :
    IsIso f ↔ ∃ g : Y ⟶ X, f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y :=
  ⟨fun h => h.out, fun h => ⟨h⟩⟩

/-- qt-def-unitary-functor, characterisation: a unitary functor sends unitaries to unitaries. -/
theorem Functor.IsUnitary.map_isUnitary {C D : Type*} [Category C] [Preadditive C] [Linear ℂ C]
    [DaggerCategory C] [Category D] [Preadditive D] [Linear ℂ D] [DaggerCategory D]
    {F : C ⥤ D} (hF : F.IsUnitary) {X Y : C} {f : X ⟶ Y} (hf : IsUnitary f) :
    IsUnitary (F.map f) :=
  ⟨by rw [← hF.map_dagger, ← F.map_comp, hf.hom_dagger_id, F.map_id],
    by rw [← hF.map_dagger, ← F.map_comp, hf.dagger_hom_id, F.map_id]⟩

/-- qt-def-unitary-functor, agreement: a unitary functor is exactly a functor that is additive
and `ℂ`-linear (Mathlib's `Functor.Additive`, `Functor.Linear ℂ`) and preserves the dagger
(`Functor.PreservesDagger`). -/
theorem Functor.isUnitary_iff {C D : Type*} [Category C] [Preadditive C] [Linear ℂ C]
    [DaggerCategory C] [Category D] [Preadditive D] [Linear ℂ D] [DaggerCategory D]
    (F : C ⥤ D) : F.IsUnitary ↔ ∃ _ : F.Additive, F.Linear ℂ ∧ F.PreservesDagger := by
  constructor
  · intro h
    have : F.Additive := ⟨fun {_ _ f g} => h.map_add f g⟩
    exact ⟨this, ⟨fun f c => h.map_smul c f⟩, ⟨fun f => h.map_dagger f⟩⟩
  · rintro ⟨_, _, _⟩
    exact ⟨fun _ _ => F.map_add, fun c f => F.map_smul c f,
      fun f => Functor.PreservesDagger.map_dagger f⟩

section FusionCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Limits.HasZeroMorphisms C]

/-- qt-con-a-fusion-theory-as-a-category, characterisation: a morphism `(a, b) ⟶ (c)` is exactly a
fusion operator in `V_{ab}^c = Hom(a ⊗ b, c)`. -/
theorem fusionTheoryCategory_hom_pair (a b c : SimpleClass C) :
    Nonempty (@Quiver.Hom (FusionTheoryCategory C) _ [a, b] [c] ≃
      fusionSpace a.1.out b.1.out c.1.out) :=
  ⟨InducedCategory.homEquiv⟩

/-- qt-con-a-fusion-theory-as-a-category, degenerate: the empty sequence is isomorphic to the
one-particle sequence `(1)` of the vacuum. -/
theorem fusionTheoryCategory_nil_iso_unit [Simple (𝟙_ C)] :
    Nonempty (@Iso (FusionTheoryCategory C) _ [] [SimpleClass.unit]) :=
  ⟨InducedCategory.isoMk (Quotient.mk_out (s := isIsomorphicSetoid C) (𝟙_ C)).some.symm⟩

end FusionCategory

section Breaking

variable {G M Γ : Type u} [Group G] [CommGroup Γ]

/-- qt-def-weak-symmetry-breaking, characterisation: if two commuting
symmetries `g`, `h` have lifts on some sector that do not commute (Kitaev: the translations commute
only up to `-1` on `e`), the symmetry is weakly broken. -/
theorem isWeaklyBroken_of_lifts (S : SectorSymmetry G M Γ) (a : M) {g h : G}
    (hgh : g * h = h * g) (x y : S.SectorGroup a) (hx : ((S.extension a).rightHom x : G) = g)
    (hy : ((S.extension a).rightHom y : G) = h) (hxy : x * y ≠ y * x) : S.IsWeaklyBroken := by
  refine Or.inr ⟨a, ⟨fun s => hxy ?_⟩⟩
  have lift : ∀ z : S.SectorGroup a,
      ∃ n, z = (S.extension a).inl n * s ((S.extension a).rightHom z) := by
    intro z
    have hz : z * (s ((S.extension a).rightHom z))⁻¹ ∈ (S.extension a).rightHom.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, GroupExtension.Splitting.rightHom_splitting,
        mul_inv_cancel]
    rw [← (S.extension a).range_inl_eq_ker_rightHom] at hz
    obtain ⟨n, hn⟩ := MonoidHom.mem_range.mp hz
    exact ⟨n, by rw [hn, inv_mul_cancel_right]⟩
  have key : ∀ (m₁ m₂ : Γ) (u v : S.SectorGroup a),
      (S.extension a).inl m₁ * u * ((S.extension a).inl m₂ * v) =
        (S.extension a).inl (m₁ * m₂) * (u * v) := by
    intro m₁ m₂ u v
    rw [map_mul, mul_assoc ((S.extension a).inl m₁) u, ← mul_assoc u, ← S.central a m₂ u]
    simp only [mul_assoc]
  have hc : (S.extension a).rightHom x * (S.extension a).rightHom y =
      (S.extension a).rightHom y * (S.extension a).rightHom x :=
    Subtype.ext (by rw [Subgroup.coe_mul, Subgroup.coe_mul, hx, hy, hgh])
  obtain ⟨n₁, h₁⟩ := lift x
  obtain ⟨n₂, h₂⟩ := lift y
  rw [h₁, h₂, key, key, mul_comm n₁ n₂, ← map_mul s, ← map_mul s, hc]

/-- Only symmetries that fix a sector are realised on it. -/
theorem perm_rightHom_apply (S : SectorSymmetry G M Γ) (a : M) (e : S.SectorGroup a) :
    S.perm ((S.extension a).rightHom e) a = a :=
  ((S.extension a).rightHom e).2

/-- Sectors that a symmetry exchanges have isomorphic groups of operators. -/
theorem nonempty_mulEquiv_of_perm_eq (S : SectorSymmetry G M Γ) {g : G} {a b : M}
    (h : S.perm g a = b) : Nonempty (S.SectorGroup a ≃* S.SectorGroup b) := by
  subst h
  exact ⟨(S.exists_conj g a).choose⟩

/-- Sectors that a symmetry exchanges are broken alike: the operators on one can be chosen to
multiply as the symmetries do if those on the other can. -/
theorem nonempty_splitting_of_perm_eq (S : SectorSymmetry G M Γ) {g : G} {a b : M}
    (h : S.perm g a = b) (ha : Nonempty (S.extension a).Splitting) :
    Nonempty (S.extension b).Splitting := by
  subst h
  obtain ⟨s⟩ := ha
  obtain ⟨c, -, hc⟩ := S.exists_conj g a
  have key (x : ((MulAction.stabilizer (Equiv.Perm M) (S.perm g a)).comap S.perm : Subgroup G)) :
      g⁻¹ * x * g ∈ (MulAction.stabilizer (Equiv.Perm M) a).comap S.perm := by
    have hx : S.perm x (S.perm g a) = S.perm g a := x.2
    show S.perm (g⁻¹ * x * g) a = a
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hx, map_inv,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  refine ⟨⟨⟨⟨fun x => c (s ⟨g⁻¹ * x * g, key x⟩), ?_⟩, ?_⟩, ?_⟩⟩
  · rw [← map_one c, ← map_one s]
    congr 2
    exact Subtype.ext (by simp)
  · intro x y
    show c (s _) = c (s _) * c (s _)
    rw [← map_mul, ← map_mul]
    congr 2
    exact Subtype.ext (by simp [mul_assoc])
  · intro x
    refine Subtype.ext ((hc _).trans ?_)
    rw [GroupExtension.Splitting.rightHom_splitting]
    simp [mul_assoc]

/-- The cyclic group of order four and the Klein group cannot both be the operators on sectors that a
symmetry exchanges. -/
theorem perm_ne_of_mulEquiv (S : SectorSymmetry G M Γ) (a b : M)
    (ea : S.SectorGroup a ≃* Multiplicative (ZMod 4))
    (eb : S.SectorGroup b ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) (g : G) :
    S.perm g a ≠ b := fun h => by
  obtain ⟨c⟩ := nonempty_mulEquiv_of_perm_eq S h
  have sq : ∀ x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), x * x = 1 := by decide
  have h4 : (ea.symm.trans (c.trans eb)) (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1) = 1 := by
    rw [map_mul, sq]
  exact absurd ((MulEquiv.map_eq_one_iff _).1 h4) (by decide)

/-- Sectors that no symmetry moves, with a central extension of the whole group on each: the case
that Kitaev describes. -/
def fixedSectorSymmetry (E : M → Type u) [∀ a, Group (E a)] (ext : ∀ a, GroupExtension Γ (E a) G)
    (central : ∀ a n e, (ext a).inl n * e = e * (ext a).inl n) : SectorSymmetry G M Γ where
  perm := 1
  SectorGroup := E
  extension a :=
    { inl := (ext a).inl
      rightHom := (ext a).rightHom.codRestrict
        ((MulAction.stabilizer (Equiv.Perm M) a).comap 1) fun _ => rfl
      inl_injective := (ext a).inl_injective
      range_inl_eq_ker_rightHom := by
        rw [(ext a).range_inl_eq_ker_rightHom]
        ext e
        exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      rightHom_surjective g := ((ext a).rightHom_surjective g.1).imp fun _ h => Subtype.ext h }
  central := central
  exists_conj g a := by
    obtain ⟨x, hx⟩ := (ext a).rightHom_surjective g
    refine ⟨MulAut.conj x, fun n => ?_, fun e => ?_⟩
    · show x * (ext a).inl n * x⁻¹ = (ext a).inl n
      rw [← central, mul_inv_cancel_right]
    · show (ext a).rightHom (x * e * x⁻¹) = g * (ext a).rightHom e * g⁻¹
      rw [map_mul, map_mul, map_inv, hx]

/-- The extension `1 → Γ → Γ × H → H → 1`: symmetries that act without phases. -/
def prodExtension (Γ H : Type*) [Group Γ] [Group H] : GroupExtension Γ (Γ × H) H where
  inl := MonoidHom.inl _ _
  rightHom := MonoidHom.snd _ _
  inl_injective _ _ h := (Prod.mk.inj h).1
  range_inl_eq_ker_rightHom := by
    ext ⟨n, g⟩
    exact ⟨fun ⟨_, h⟩ => (Prod.mk.inj h).2.symm, fun h => ⟨n, Prod.ext rfl (Eq.symm h)⟩⟩
  rightHom_surjective := Prod.snd_surjective

/-- In `prodExtension` the phases are central. -/
theorem prodExtension_central {H : Type*} [Group H] (n : Γ) (e : Γ × H) :
    (prodExtension Γ H).inl n * e = e * (prodExtension Γ H).inl n :=
  Prod.ext (mul_comm n e.1) ((one_mul e.2).trans (mul_one e.2).symm)

/-- Symmetries that permute the sectors in any way and act on each of them without phases. -/
def permSectorSymmetry (perm : G →* Equiv.Perm M) : SectorSymmetry G M Γ where
  perm := perm
  SectorGroup a := Γ × ((MulAction.stabilizer (Equiv.Perm M) a).comap perm : Subgroup G)
  extension _ := prodExtension Γ _
  central _ := prodExtension_central
  exists_conj g a := by
    have h : ((MulAction.stabilizer (Equiv.Perm M) a).comap perm).map (MulAut.conj g).toMonoidHom =
        (MulAction.stabilizer (Equiv.Perm M) (perm g a)).comap perm := by
      ext x
      rw [Subgroup.mem_map_equiv]
      show perm (g⁻¹ * x * g) a = a ↔ perm x (perm g a) = perm g a
      rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    let c := ((MulAut.conj g).subgroupMap ((MulAction.stabilizer (Equiv.Perm M) a).comap perm)).trans
      (MulEquiv.subgroupCongr h)
    exact ⟨(MulEquiv.refl Γ).prodCongr c, fun n => Prod.ext rfl (map_one c), fun e => rfl⟩

variable (G M Γ) in
/-- The trivial action: no sector is moved, and there are no phases. -/
def trivialSectorSymmetry : SectorSymmetry G M Γ := permSectorSymmetry 1

/-- qt-def-weak-symmetry-breaking, degenerate: the trivial action (no permutation, split
extensions) is not weakly broken. -/
theorem not_isWeaklyBroken_trivial : ¬ (trivialSectorSymmetry G M Γ).IsWeaklyBroken := by
  rintro (h | ⟨_, h⟩)
  · exact h rfl
  · exact h.false ⟨MonoidHom.inr _ _, fun _ => rfl⟩

/-- Symmetries that act without phases are weakly broken exactly when they move a sector. -/
theorem isWeaklyBroken_permSectorSymmetry (perm : G →* Equiv.Perm M) :
    (permSectorSymmetry perm : SectorSymmetry G M Γ).IsWeaklyBroken ↔ perm ≠ 1 :=
  ⟨fun h => h.resolve_right fun ⟨_, h'⟩ => h'.false ⟨MonoidHom.inr _ _, fun _ => rfl⟩, Or.inl⟩

end Breaking

section Toric

/-- The automorphism `(s, a) ↦ (s · (-1)^{k a}, a)` of `ℤˣ × ℤ`. -/
@[simps]
def signTwist (k : ℤ) : MulAut (ℤˣ × Multiplicative ℤ) where
  toFun n := (n.1 * (-1) ^ (k * n.2.toAdd), n.2)
  invFun n := (n.1 * (-1) ^ (k * n.2.toAdd), n.2)
  left_inv n := Prod.ext (by simp only [mul_assoc, Int.units_mul_self, mul_one]) rfl
  right_inv n := Prod.ext (by simp only [mul_assoc, Int.units_mul_self, mul_one]) rfl
  map_mul' n m := Prod.ext (by
      simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, mul_add, zpow_add]
      ac_rfl) rfl

/-- `ℤ` acting on `ℤˣ × ℤ` by sign twists, `k ↦ signTwist k`. -/
def signTwistHom : Multiplicative ℤ →* MulAut (ℤˣ × Multiplicative ℤ) where
  toFun k := signTwist k.toAdd
  map_one' := MulEquiv.ext fun n => Prod.ext (by
    simp only [signTwist_apply, toAdd_one, zero_mul, zpow_zero, mul_one, MulAut.one_apply]) rfl
  map_mul' k l := MulEquiv.ext fun n => Prod.ext (by
    simp only [signTwist_apply, toAdd_mul, add_mul, zpow_add, MulAut.mul_apply, mul_assoc,
      mul_comm ((-1 : ℤˣ) ^ (k.toAdd * n.2.toAdd))]) rfl

/-- The mod-2 discrete Heisenberg group: the central extension of `ℤ²` by `ℤˣ` in which the lifts
`(0, 1, 0)`, `(0, 0, 1)` of the two generators commute up to `-1`. -/
abbrev HeisenbergMod2 := (ℤˣ × Multiplicative ℤ) ⋊[signTwistHom] Multiplicative ℤ

/-- `HeisenbergMod2` as an extension `1 → ℤˣ → HeisenbergMod2 → ℤ² → 1`. -/
def heisenbergExtension : GroupExtension ℤˣ HeisenbergMod2 (Multiplicative (ℤ × ℤ)) where
  inl := SemidirectProduct.inl.comp (MonoidHom.inl ℤˣ (Multiplicative ℤ))
  rightHom :=
    { toFun := fun e => Multiplicative.ofAdd (e.left.2.toAdd, e.right.toAdd)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  inl_injective _ _ h := congrArg (fun e : HeisenbergMod2 => e.left.1) h
  range_inl_eq_ker_rightHom := by
    ext ⟨⟨s, a⟩, b⟩
    constructor
    · rintro ⟨t, ht⟩
      rw [← ht]
      rfl
    · intro h
      have h' : ((a.toAdd, b.toAdd) : ℤ × ℤ) = (0, 0) := h
      obtain ⟨ha, hb⟩ := Prod.mk.inj h'
      exact ⟨s, SemidirectProduct.ext (Prod.ext rfl ha.symm) hb.symm⟩
  rightHom_surjective g := ⟨⟨(1, Multiplicative.ofAdd g.toAdd.1), Multiplicative.ofAdd g.toAdd.2⟩,
    rfl⟩

/-- `ℤˣ` is central in `HeisenbergMod2`. -/
theorem heisenbergExtension_central (n : ℤˣ) (e : HeisenbergMod2) :
    heisenbergExtension.inl n * e = e * heisenbergExtension.inl n := by
  obtain ⟨⟨s, a⟩, b⟩ := e
  refine SemidirectProduct.ext (Prod.ext ?_ ?_) ?_
  · show n * (s * (-1) ^ ((0 : ℤ) * a.toAdd)) = s * (n * (-1) ^ (b.toAdd * 0))
    rw [zero_mul, mul_zero, zpow_zero, mul_one, mul_one, mul_comm]
  · show (1 : Multiplicative ℤ) * a = a * 1
    rw [one_mul, mul_one]
  · show (1 : Multiplicative ℤ) * b = b * 1
    rw [one_mul, mul_one]

/-- The symmetry operators on a sector of the `Jm < 0` model: the Heisenberg extension on a
sector carrying an `e`-charge (`true`), the split extension `ℤˣ × ℤ²` otherwise (`false`). -/
def toricSectorGroup : Bool → Type
  | true => HeisenbergMod2
  | false => ℤˣ × Multiplicative (ℤ × ℤ)

/-- `toricSectorGroup b` is a group. -/
instance toricSectorGroup.group : ∀ b, Group (toricSectorGroup b)
  | true => inferInstanceAs (Group HeisenbergMod2)
  | false => inferInstanceAs (Group (ℤˣ × Multiplicative (ℤ × ℤ)))

/-- The extension of `ℤ²` by `ℤˣ` on a sector. -/
def toricExtension : ∀ b, GroupExtension ℤˣ (toricSectorGroup b) (Multiplicative (ℤ × ℤ))
  | true => heisenbergExtension
  | false => prodExtension _ _

/-- `ℤˣ` is central in the group of every sector. -/
theorem toricExtension_central :
    ∀ b (n : ℤˣ) (e : toricSectorGroup b),
      (toricExtension b).inl n * e = e * (toricExtension b).inl n
  | true => heisenbergExtension_central
  | false => prodExtension_central

/-- The sectors `0 = 1`, `1 = e`, `2 = m`, `3 = ε` of the toric code; the odd ones carry an
`e`-charge. -/
def toricCharged (a : Fin 4) : Bool := a.val % 2 == 1

/-- The lattice translations `ℤ²` acting on the four sectors of the `Jm < 0` model: sectors are
fixed, and an `e`-charged sector carries the Heisenberg extension (an `e`-particle picks up `-1`
around each plaquette). -/
def toricSectorSymmetry : SectorSymmetry (Multiplicative (ℤ × ℤ)) (Fin 4) ℤˣ :=
  fixedSectorSymmetry (fun a => toricSectorGroup (toricCharged a))
    (fun a => toricExtension (toricCharged a)) fun a => toricExtension_central (toricCharged a)

/-- qt-def-weak-symmetry-breaking: in the `Jm < 0` model the lifts to the
`e`-sector of the two lattice translations commute only up to `-1`, and the translation symmetry
is weakly broken. -/
theorem toricSectorSymmetry_weak_breaking :
    ∃ x y : toricSectorSymmetry.SectorGroup 1,
      ((toricSectorSymmetry.extension 1).rightHom x : Multiplicative (ℤ × ℤ)) =
        Multiplicative.ofAdd (1, 0) ∧
      ((toricSectorSymmetry.extension 1).rightHom y : Multiplicative (ℤ × ℤ)) =
        Multiplicative.ofAdd (0, 1) ∧
      x * y = (toricSectorSymmetry.extension 1).inl (-1) * (y * x) ∧
      toricSectorSymmetry.IsWeaklyBroken := by
  let x : HeisenbergMod2 := ⟨(1, Multiplicative.ofAdd 1), 1⟩
  let y : HeisenbergMod2 := ⟨1, Multiplicative.ofAdd 1⟩
  have hxy : x * y = heisenbergExtension.inl (-1) * (y * x) :=
    SemidirectProduct.ext (Prod.ext (by decide) rfl) rfl
  refine ⟨x, y, rfl, rfl, hxy, isWeaklyBroken_of_lifts toricSectorSymmetry 1
    (mul_comm _ _) x y rfl rfl fun h => ?_⟩
  have h' : x * y = y * x := h
  rw [h'] at hxy
  have h1 : heisenbergExtension.inl (-1) = 1 :=
    mul_right_cancel (hxy.symm.trans (one_mul _).symm)
  exact absurd (heisenbergExtension.inl_injective (h1.trans (map_one _).symm)) (by decide)

end Toric

section Inhabitants

/-- The translation by a lattice vector in the Abelian phase of the honeycomb model interchanges
two superselection sectors (Kitaev, Sec. 5.2 and Appendix F, p. 104): `ℤ` acts on the four
sectors `0 = 1`, `1 = e`, `2 = m`, `3 = ε` of the toric code through the transposition `(e m)`;
on each sector the translations that fix it act without phases. -/
def honeycombSectorSymmetry : SectorSymmetry (Multiplicative ℤ) (Fin 4) ℤˣ :=
  permSectorSymmetry (zpowersHom (Equiv.Perm (Fin 4)) (Equiv.swap 1 2))

/-- The generating translation acts as `(e m)`. -/
theorem honeycombSectorSymmetry_perm_one :
    honeycombSectorSymmetry.perm (Multiplicative.ofAdd (1 : ℤ)) = Equiv.swap 1 2 := by
  show Equiv.swap (1 : Fin 4) 2 ^ (Multiplicative.ofAdd (1 : ℤ)).toAdd = _
  rw [toAdd_ofAdd, zpow_one]

/-- The honeycomb translation permutes sectors
non-trivially (`e ≠ m`). -/
theorem honeycombSectorSymmetry_perm_ne_one : honeycombSectorSymmetry.perm ≠ 1 := fun h => by
  have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ℤ))
  rw [honeycombSectorSymmetry_perm_one, MonoidHom.one_apply, Equiv.swap_eq_one_iff] at h1
  exact absurd h1 (by decide)

/-- The translational symmetry of the Abelian honeycomb
phase is weakly broken — by permuting sectors (Kitaev's first mechanism, p. 104). -/
theorem honeycombSectorSymmetry_isWeaklyBroken : honeycombSectorSymmetry.IsWeaklyBroken :=
  Or.inl honeycombSectorSymmetry_perm_ne_one

/-- qt-def-weak-symmetry-breaking: the `Jm < 0` toric translation symmetry is not the
trivial action (it is weakly broken, the trivial action is not). -/
theorem toricSectorSymmetry_ne_trivial :
    toricSectorSymmetry ≠ trivialSectorSymmetry (Multiplicative (ℤ × ℤ)) (Fin 4) ℤˣ := fun h => by
  obtain ⟨_, _, _, _, _, hw⟩ := toricSectorSymmetry_weak_breaking
  rw [h] at hw
  exact not_isWeaklyBroken_trivial hw

end Inhabitants

/-- qt-def-isomorphism-category-theory, agreement: an isomorphism `A ≅ B` (Mathlib's `Iso`) exists
exactly when there are `f : A ⟶ B` and `f⁻¹ : B ⟶ A` with `f⁻¹ f = id_A` and `f f⁻¹ = id_B`
(Kitaev's definition). Catalogue: qt-def-isomorphism-category-theory. -/
theorem nonempty_iso_iff_exists_inverse {A : Type*} [Category A] (X Y : A) :
    Nonempty (Iso X Y) ↔ ∃ (f : X ⟶ Y) (g : Y ⟶ X), f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y :=
  ⟨fun ⟨e⟩ => ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩,
    fun ⟨f, g, h₁, h₂⟩ => ⟨⟨f, g, h₁, h₂⟩⟩⟩

/-- qt-def-monoidal-natural-transformation, agreement: Mathlib's `NatTrans.IsMonoidal h` is
Kitaev's morphism of tensor functors `(G, Γ, γ) → (H, Φ, φ)`: the unit condition `h_1 ∘ γ = φ`
and the square `h_{X ✷ Y} ∘ Γ_{X,Y} = Φ_{X,Y} ∘ (h_X ✷ h_Y)`, for (lax) monoidal `G`, `H`.
Catalogue: qt-def-monoidal-natural-transformation. -/
theorem natTrans_isMonoidal_iff {C D : Type*} [Category C] [MonoidalCategory C] [Category D]
    [MonoidalCategory D] {G H : C ⥤ D} [G.LaxMonoidal] [H.LaxMonoidal] (h : G ⟶ H) :
    NatTrans.IsMonoidal h ↔ (Functor.LaxMonoidal.ε G ≫ h.app (𝟙_ C) = Functor.LaxMonoidal.ε H ∧
      ∀ X Y : C, Functor.LaxMonoidal.μ G X Y ≫ h.app (X ⊗ Y) =
        (h.app X ⊗ₘ h.app Y) ≫ Functor.LaxMonoidal.μ H X Y) :=
  ⟨fun hm => ⟨hm.unit, hm.tensor⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩⟩

end CategoryTheory.FusionTheorySanity

