import Canon.AlgebraicGeometry.FarguesFontaine.BeilinsonDrinfeld.Divisor
import Canon.AlgebraicGeometry.FarguesFontaine.AffineGrassmannian.Schubert
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.Types
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.DivMod

universe u v w

open CategoryTheory Opposite PeriodSheaf AlgebraicGeometry

noncomputable section

/-- `𝔾_m` over `ℤ`, the group functor `R ↦ Rˣ`. -/
local notation "𝔾ₘℤ" => forget₂ (CommAlgCat ℤ) CommRingCat ⋙
  forget₂ CommRingCat CommMonCat ⋙ forget₂ CommMonCat MonCat ⋙ MonCat.units

local notation "I₂" => Ideal.span {(2 : ℤ)}
local notation "B₂" => BDivPlus I₂
local notation "J₂" => Ideal.map (algebraMap ℤ B₂) I₂

namespace FarguesFontaine.DivisorSanity

/-- The presheaf `S ↦ (S → Bool)` on `Type`. -/
def boolFns : Typeᵒᵖ ⥤ Type where
  obj S := S.unop → Bool
  map f := TypeCat.ofHom fun a t => a (f.unop t)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The one-point types, the geometric points of `Type`. -/
def onePoint : ObjectProperty Type := fun T => Nonempty (Unique T)

/-- `F¹/Σ₁ ≅ F` naturally, so `Div¹_X` is the previously defined `Div¹`.
Catalogue: nt-def-base-spaces-of-the-beilinson-drinfeld-grassmannian-div-d-y-d. -/
theorem symmetricPower_one_iso {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type w) :
    Nonempty (F.symmetricPower 1 ≅ F) :=
  ⟨NatIso.ofComponents (fun S => (Sym.oneEquiv.symm : Sym (F.obj S) 1 ≃ F.obj S).toIso)
    fun {S T} f => by
      ext s
      obtain ⟨a, rfl⟩ := Sym.oneEquiv.surjective s
      rfl⟩

/-- Degenerate case `d = 0`: `Div⁰` is a point.
Catalogue: nt-def-base-spaces-of-the-beilinson-drinfeld-grassmannian-div-d-y-d. -/
theorem symmetricPower_zero_unique {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type w) (S : Cᵒᵖ) :
    Nonempty (Unique ((F.symmetricPower 0).obj S)) :=
  ⟨(Sym.uniqueZero : Unique (Sym (F.obj S) 0))⟩

/-- Non-instance of a labelled carrier: a point of `Div²` forgets the order of its two divisors.
Catalogue: nt-def-base-spaces-of-the-beilinson-drinfeld-grassmannian-div-d-y-d. -/
theorem symmetricPower_two_swap {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type w) (S : Cᵒᵖ)
    (a b : F.obj S) :
    (a ::ₛ b ::ₛ Sym.nil : (F.symmetricPower 2).obj S) = b ::ₛ a ::ₛ Sym.nil :=
  Sym.cons_swap a b Sym.nil

/-- `id` and `not` stay distinct at every point `t : T → Bool`. -/
theorem map_id_ne_map_not {T : Type} [Inhabited T] (g : T ⟶ Bool) :
    boolFns.map g.op (id : Bool → Bool) ≠ boolFns.map g.op not := fun h => by
  have h1 := congrFun h default
  change id (g default) = !(g default) at h1
  cases hb : g default <;> simp [hb] at h1

/-- `{id, not}` lies in `(Div²)_{≠}`: the two members differ at every geometric point.
Catalogue: nt-not-locus-of-distinct-untilts-div-d-y-and-its-lift-to-div-1-y-d. -/
theorem idNot_mem_symmetricPowerDistinct :
    ((id ::ₛ not ::ₛ Sym.nil : Sym (Bool → Bool) 2) : (boolFns.symmetricPower 2).obj (op Bool)) ∈
      (boolFns.symmetricPowerDistinct 2 onePoint).obj (op Bool) := by
  rintro T g ⟨hU⟩
  have : Inhabited T := ⟨hU.default⟩
  show (boolFns.map g.op (id : Bool → Bool) ::ₘ {boolFns.map g.op not} : Multiset (T → Bool)).Nodup
  exact Multiset.nodup_cons.2 ⟨fun hm => map_id_ne_map_not g (Multiset.mem_singleton.1 hm),
    Multiset.nodup_singleton _⟩

/-- Non-instance: `{id, const true}` is not in `(Div²)_{≠}` although `id ≠ const true` in `F(S)`:
the two members meet at the geometric point `true`.
Catalogue: nt-not-locus-of-distinct-untilts-div-d-y-and-its-lift-to-div-1-y-d. -/
theorem idTrue_not_mem_symmetricPowerDistinct :
    ((id ::ₛ (fun _ => true) ::ₛ Sym.nil : Sym (Bool → Bool) 2) :
      (boolFns.symmetricPower 2).obj (op Bool)) ∉
      (boolFns.symmetricPowerDistinct 2 onePoint).obj (op Bool) := by
  intro h
  have h1 := h (TypeCat.ofHom fun _ : Unit => true) ⟨⟨⟨()⟩, fun _ => rfl⟩⟩
  change ((fun _ => true : Unit → Bool) ::ₘ {(fun _ => true : Unit → Bool)} :
    Multiset (Unit → Bool)).Nodup at h1
  exact (Multiset.nodup_cons.1 h1).1 (Multiset.mem_singleton_self _)

/-- `(id, not)` lies in `(Div¹)²_{≠}`.
Catalogue: nt-not-locus-of-distinct-untilts-div-d-y-and-its-lift-to-div-1-y-d. -/
theorem idNot_mem_tuplePowerDistinct :
    (![id, not] : (boolFns.tuplePower 2).obj (op Bool)) ∈
      (boolFns.tuplePowerDistinct 2 onePoint).obj (op Bool) := by
  rintro T g ⟨hU⟩
  have : Inhabited T := ⟨hU.default⟩
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij (map_id_ne_map_not g)
  · exact absurd hij.symm (map_id_ne_map_not g)
  · rfl

/-- Non-instance: `(id, const true)` is not in `(Div¹)²_{≠}` (they meet at `true`).
Catalogue: nt-not-locus-of-distinct-untilts-div-d-y-and-its-lift-to-div-1-y-d. -/
theorem idTrue_not_mem_tuplePowerDistinct :
    (![id, fun _ => true] : (boolFns.tuplePower 2).obj (op Bool)) ∉
      (boolFns.tuplePowerDistinct 2 onePoint).obj (op Bool) := by
  intro h
  have h1 := h (TypeCat.ofHom fun _ : Unit => true) ⟨⟨⟨()⟩, fun _ => rfl⟩⟩
  exact absurd (@h1 0 1 rfl) (by decide)

/-- Non-instance of an unordered carrier: `(Div¹)²` remembers the labelling.
Catalogue: nt-not-locus-of-distinct-untilts-div-d-y-and-its-lift-to-div-1-y-d. -/
theorem tuplePower_ordered :
    (![id, not] : (boolFns.tuplePower 2).obj (op Bool)) ≠ ![not, id] := fun h => by
  have h1 := congrFun (congrFun h 0) true
  exact absurd h1 (by decide)

/-- Degenerate case `d = 0`: `(Div¹)⁰` is a point.
Catalogue: nt-not-locus-of-distinct-untilts-div-d-y-and-its-lift-to-div-1-y-d. -/
theorem tuplePower_zero_unique {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Type w) (S : Cᵒᵖ) :
    Nonempty (Unique ((F.tuplePower 0).obj S)) :=
  ⟨(inferInstance : Unique (Fin 0 → F.obj S))⟩

/-- Test (sheaf quotient): for a `J`-sheaf `F`, `F¹/Σ₁` taken in sheaves is `F` (`Div¹` is
recovered).
Catalogue: nt-def-base-spaces-of-the-beilinson-drinfeld-grassmannian-div-d-y-d. -/
theorem symmetricPowerSheaf_one_iso {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J (Type w)] (F : Sheaf J (Type w)) :
    Nonempty (Functor.symmetricPowerSheaf J F.obj 1 ≅ F) :=
  ⟨(presheafToSheaf J (Type w)).mapIso (symmetricPower_one_iso F.obj).some ≪≫
    (sheafificationIso F).symm⟩

/-- Degenerate case `d = 0`: `Div⁰` taken in sheaves is the terminal sheaf.
Catalogue: nt-def-base-spaces-of-the-beilinson-drinfeld-grassmannian-div-d-y-d. -/
theorem symmetricPowerSheaf_zero_isTerminal {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) [HasSheafify J (Type w)] (F : Cᵒᵖ ⥤ Type w) :
    Nonempty (Limits.IsTerminal (Functor.symmetricPowerSheaf J F 0)) := by
  have h : Limits.IsTerminal (F.symmetricPower 0) :=
    Limits.IsTerminal.ofUniqueHom
      (fun G => { app := fun S => TypeCat.ofHom fun _ => (default : Sym (F.obj S) 0) })
      (fun G f => by
        ext S x
        exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton (Sym (F.obj S) 0))) _ _)
  exact ⟨h.isTerminalObj (presheafToSheaf J (Type w))⟩

/-- Agreement with `symmetricPowerSheaf`: where Mathlib sheafifies (and, as Mathlib assumes for
`toSheafify` to be locally bijective, `J.W` is the locally bijective maps, an instance for
`Type (max u v)`), `toSheafify` exhibits `symmetricPowerSheaf J F d` as `F^d/Σ_d` in sheaves.
Catalogue: nt-def-base-spaces-of-the-beilinson-drinfeld-grassmannian-div-d-y-d. -/
theorem isSymmetricPowerSheaf_toSheafify {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) [HasSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
    (F : Cᵒᵖ ⥤ Type w) (d : ℕ) :
    Functor.IsSymmetricPowerSheaf J F d (Functor.symmetricPowerSheaf J F d).obj
      (toSheafify J (F.symmetricPower d)) where
  isSheaf := (isSheaf_iff_isSheaf_of_type J _).1 (Functor.symmetricPowerSheaf J F d).property
  locallySurjective := inferInstance
  locallyInjective := inferInstance

/-- Test (sheaf quotient, no sheafification): for a `J`-sheaf `F`, `F` itself with the
isomorphism `F¹/Σ₁ ≅ F` (`symmetricPower_one_iso`) is `F¹/Σ₁` in sheaves (`Div¹` is recovered).
Catalogue: nt-def-base-spaces-of-the-beilinson-drinfeld-grassmannian-div-d-y-d. -/
theorem isSymmetricPowerSheaf_one {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (F : Cᵒᵖ ⥤ Type w) (hF : Presieve.IsSheaf J F) (e : F.symmetricPower 1 ≅ F) :
    Functor.IsSymmetricPowerSheaf J F 1 F e.hom where
  isSheaf := hF
  locallySurjective := inferInstance
  locallyInjective := inferInstance

/-- On the large site `Type` (`Type : Type 1`, homs in `Type`) with values in the hom universe, as
for `Perf`, and the trivial topology, the presheaf quotient with `𝟙` is `F²/Σ₂` in sheaves.
Catalogue: nt-def-base-spaces-of-the-beilinson-drinfeld-grassmannian-div-d-y-d. -/
theorem isSymmetricPowerSheaf_bot_id :
    Functor.IsSymmetricPowerSheaf ⊥ boolFns 2 (boolFns.symmetricPower 2) (𝟙 _) where
  isSheaf := Presieve.isSheaf_bot
  locallySurjective := inferInstance
  locallyInjective := inferInstance

/-- The map from `F²/Σ₂` to the terminal presheaf. -/
def toPUnit : boolFns.symmetricPower 2 ⟶ (Functor.const Typeᵒᵖ).obj PUnit where
  app _ := TypeCat.ofHom fun _ => PUnit.unit

/-- Non-instance: the terminal sheaf is not `F²/Σ₂` although it is a sheaf and `F²/Σ₂ → ∗` is
locally surjective: the map identifies the distinct sections `{id, id}` and `{not, not}`, and is
not locally injective.
Catalogue: nt-def-base-spaces-of-the-beilinson-drinfeld-grassmannian-div-d-y-d. -/
theorem not_isSymmetricPowerSheaf_toPUnit :
    ¬ Functor.IsSymmetricPowerSheaf ⊥ boolFns 2 _ toPUnit := fun h => by
  have h1 := h.locallyInjective.equalizerSieve_mem (X := op Bool)
    ((id ::ₛ id ::ₛ Sym.nil : Sym (Bool → Bool) 2) : (boolFns.symmetricPower 2).obj (op Bool))
    (not ::ₛ not ::ₛ Sym.nil) rfl
  have h2 := (Presheaf.equalizerSieve_eq_top_iff _ _).1 (GrothendieckTopology.bot_covering.1 h1)
  have h3 := congrArg (fun s : Sym (Bool → Bool) 2 => (s : Multiset (Bool → Bool)).map
    fun f => f true) h2
  exact absurd h3 (by decide)

/-- `(Div^d)_{≠}` is a sheaf: a subsheaf of the sheaf quotient `D`, not only a subpresheaf.
Catalogue: nt-not-locus-of-distinct-untilts-div-d-y-and-its-lift-to-div-1-y-d. -/
theorem symmetricPowerDistinctSheaf_isSheaf {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (F : Cᵒᵖ ⥤ Type w) (d : ℕ) (P : ObjectProperty C)
    {D : Cᵒᵖ ⥤ Type w} (q : F.symmetricPower d ⟶ D)
    (hq : Functor.IsSymmetricPowerSheaf J F d D q) :
    Presieve.IsSheaf J (F.symmetricPowerDistinctSheaf d P J q).toFunctor :=
  Subfunctor.sheafify_isSheaf _ hq.isSheaf

/-- For the trivial topology `⊥` and `q` injective at `S`, a multiset whose image lies in the sheaf
locus lies in the presheaf locus. -/
theorem mem_symmetricPowerDistinct_of_mem_bot {C : Type u} [Category.{v} C]
    (F : Cᵒᵖ ⥤ Type w) (d : ℕ) (P : ObjectProperty C) {D : Cᵒᵖ ⥤ Type w}
    (q : F.symmetricPower d ⟶ D) {S : Cᵒᵖ} (hinj : Function.Injective (q.app S))
    (s : (F.symmetricPower d).obj S)
    (h : q.app S s ∈ (F.symmetricPowerDistinctSheaf d P ⊥ q).obj S) :
    s ∈ (F.symmetricPowerDistinct d P).obj S := by
  have h1 : ((F.symmetricPowerDistinct d P).image q).sieveOfSection (q.app S s) (𝟙 _) := by
    rw [GrothendieckTopology.bot_covering.1 h]; trivial
  simp only [Subfunctor.sieveOfSection_apply, op_id, Functor.map_id_apply] at h1
  obtain ⟨t, ht, he⟩ := h1
  rwa [← hinj he]

/-- `{id, not}` lies in `(Div²)_{≠}` of the sheaf quotient `q = 𝟙` on the large site `Type`, trivial
topology, values in `Type` (no sheafification functor).
Catalogue: nt-not-locus-of-distinct-untilts-div-d-y-and-its-lift-to-div-1-y-d. -/
theorem idNot_mem_symmetricPowerDistinctSheaf_id :
    ((id ::ₛ not ::ₛ Sym.nil : Sym (Bool → Bool) 2) : (boolFns.symmetricPower 2).obj (op Bool)) ∈
      (boolFns.symmetricPowerDistinctSheaf 2 onePoint ⊥ (𝟙 _)).obj (op Bool) :=
  Subfunctor.le_sheafify _ _ _ ⟨_, idNot_mem_symmetricPowerDistinct, rfl⟩

/-- Non-instance: `{id, const true}` is not in `(Div²)_{≠}` of the sheaf quotient `q = 𝟙` (values
in `Type`, trivial topology): its members meet at the geometric point `true`.
Catalogue: nt-not-locus-of-distinct-untilts-div-d-y-and-its-lift-to-div-1-y-d. -/
theorem idTrue_not_mem_symmetricPowerDistinctSheaf_id :
    ((id ::ₛ (fun _ => true) ::ₛ Sym.nil : Sym (Bool → Bool) 2) :
      (boolFns.symmetricPower 2).obj (op Bool)) ∉
      (boolFns.symmetricPowerDistinctSheaf 2 onePoint ⊥ (𝟙 _)).obj (op Bool) :=
  fun h => idTrue_not_mem_symmetricPowerDistinct
    (mem_symmetricPowerDistinct_of_mem_bot _ _ _ (𝟙 _) (fun _ _ h => h) _ h)

/-- `toSheafify` for the trivial topology is injective. -/
theorem toSheafify_bot_injective {C : Type u} [Category.{v} C]
    [HasSheafify (⊥ : GrothendieckTopology C) (Type w)] (G : Cᵒᵖ ⥤ Type w) (S : Cᵒᵖ) :
    Function.Injective ((toSheafify (⊥ : GrothendieckTopology C) G).app S) := by
  have : IsIso (toSheafify (⊥ : GrothendieckTopology C) G) :=
    isIso_toSheafify _ ((isSheaf_iff_isSheaf_of_type _ _).2 Presieve.isSheaf_bot)
  exact ((isIso_iff_bijective ((toSheafify (⊥ : GrothendieckTopology C) G).app S)).1
    inferInstance).1

/-- The presheaf `S ↦ (S → Bool)` on `Type` with values in `Type 1`. -/
def boolFnsULift : Typeᵒᵖ ⥤ Type 1 where
  obj S := ULift.{1} (S.unop → Bool)
  map f := TypeCat.ofHom fun a => ⟨fun t => a.down (f.unop t)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Example: on the large site `Type` with the canonical topology `typesGrothendieckTopology`
(covers are jointly surjective families), with `F = (S ↦ S → Bool)` and `d = 2`, the
sheafification `toSheafify` exhibits `symmetricPowerSheaf` as the symmetric square `F²/Σ₂`
taken in sheaves.
Catalogue: nt-def-base-spaces-of-the-beilinson-drinfeld-grassmannian-div-d-y-d. -/
theorem symSqSheafTypes :
    Functor.IsSymmetricPowerSheaf typesGrothendieckTopology boolFnsULift 2
      (Functor.symmetricPowerSheaf typesGrothendieckTopology boolFnsULift 2).obj
      (toSheafify typesGrothendieckTopology (boolFnsULift.symmetricPower 2)) :=
  isSymmetricPowerSheaf_toSheafify _ _ _

/-- `{id, not}` lies in the presheaf locus of `boolFnsULift`. -/
theorem idNot_mem_symmetricPowerDistinct_uLift :
    ((⟨id⟩ ::ₛ ⟨not⟩ ::ₛ Sym.nil : Sym (ULift.{1} (Bool → Bool)) 2) :
      (boolFnsULift.symmetricPower 2).obj (op Bool)) ∈
      (boolFnsULift.symmetricPowerDistinct 2 onePoint).obj (op Bool) := by
  rintro T g ⟨hU⟩
  have : Inhabited T := ⟨hU.default⟩
  show (boolFnsULift.map g.op ⟨id⟩ ::ₘ {boolFnsULift.map g.op ⟨not⟩} :
    Multiset (ULift.{1} (T → Bool))).Nodup
  exact Multiset.nodup_cons.2 ⟨fun hm => map_id_ne_map_not g
    (congrArg ULift.down (Multiset.mem_singleton.1 hm)), Multiset.nodup_singleton _⟩

/-- `{id, const true}` is not in the presheaf locus of `boolFnsULift`. -/
theorem idTrue_not_mem_symmetricPowerDistinct_uLift :
    ((⟨id⟩ ::ₛ ⟨fun _ => true⟩ ::ₛ Sym.nil : Sym (ULift.{1} (Bool → Bool)) 2) :
      (boolFnsULift.symmetricPower 2).obj (op Bool)) ∉
      (boolFnsULift.symmetricPowerDistinct 2 onePoint).obj (op Bool) := by
  intro h
  have h1 := h (TypeCat.ofHom fun _ : Unit => true) ⟨⟨⟨()⟩, fun _ => rfl⟩⟩
  change ((⟨fun _ => true⟩ : ULift.{1} (Unit → Bool)) ::ₘ {⟨fun _ => true⟩} :
    Multiset (ULift.{1} (Unit → Bool))).Nodup at h1
  exact (Multiset.nodup_cons.1 h1).1 (Multiset.mem_singleton_self _)

/-- The section `{id, not}` of the sheafification (trivial topology, `q = toSheafify`) lies in
`(Div²)_{≠}`.
Catalogue: nt-not-locus-of-distinct-untilts-div-d-y-and-its-lift-to-div-1-y-d. -/
theorem idNot_mem_symmetricPowerDistinctSheaf :
    (toSheafify ⊥ (boolFnsULift.symmetricPower 2)).app (op Bool)
        (⟨id⟩ ::ₛ ⟨not⟩ ::ₛ Sym.nil : Sym (ULift.{1} (Bool → Bool)) 2) ∈
      (boolFnsULift.symmetricPowerDistinctSheaf 2 onePoint ⊥
        (toSheafify ⊥ (boolFnsULift.symmetricPower 2))).obj (op Bool) :=
  Subfunctor.le_sheafify _ _ _ ⟨_, idNot_mem_symmetricPowerDistinct_uLift, rfl⟩

/-- Non-instance: the section `{id, const true}` of the sheafification (trivial topology,
`q = toSheafify`) is not in `(Div²)_{≠}`: its members meet at the geometric point `true`.
Catalogue: nt-not-locus-of-distinct-untilts-div-d-y-and-its-lift-to-div-1-y-d. -/
theorem idTrue_not_mem_symmetricPowerDistinctSheaf :
    (toSheafify ⊥ (boolFnsULift.symmetricPower 2)).app (op Bool)
        (⟨id⟩ ::ₛ ⟨fun _ => true⟩ ::ₛ Sym.nil : Sym (ULift.{1} (Bool → Bool)) 2) ∉
      (boolFnsULift.symmetricPowerDistinctSheaf 2 onePoint ⊥
        (toSheafify ⊥ (boolFnsULift.symmetricPower 2))).obj (op Bool) :=
  fun h => idTrue_not_mem_symmetricPowerDistinct_uLift
    (mem_symmetricPowerDistinct_of_mem_bot _ _ _ _ (toSheafify_bot_injective _ _) _ h)

/-- `(6) = (2)(3)` is a relative Cartier divisor of degree `2`.
Catalogue: nt-def-relative-cartier-divisor-of-degree-d. -/
theorem span_six_isRelativeCartierDivisor_two :
    IsRelativeCartierDivisor 2 (Ax := fun _ : Unit => ℤ) (fun _ => RingHom.id ℤ)
      (Ideal.span {(6 : ℤ)}) := by
  refine ⟨⟨6, mem_nonZeroDivisors_of_ne_zero (by norm_num), rfl⟩,
    fun _ => ⟨![Ideal.span {2}, Ideal.span {3}], ?_, ?_⟩⟩
  · intro i
    fin_cases i
    · exact ⟨PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible, 2,
        mem_nonZeroDivisors_of_ne_zero (by norm_num), rfl⟩
    · exact ⟨PrincipalIdealRing.isMaximal_of_irreducible Int.prime_three.irreducible, 3,
        mem_nonZeroDivisors_of_ne_zero (by norm_num), rfl⟩
  · rw [Ideal.map_id, Fin.prod_univ_two]
    simp [Ideal.span_singleton_mul_span_singleton]

/-- Non-instance: `(6)` is not of degree `1` (it is not a single classical point).
Catalogue: nt-def-relative-cartier-divisor-of-degree-d. -/
theorem span_six_not_isRelativeCartierDivisor_one :
    ¬ IsRelativeCartierDivisor 1 (Ax := fun _ : Unit => ℤ) (fun _ => RingHom.id ℤ)
      (Ideal.span {(6 : ℤ)}) := by
  rintro ⟨-, h⟩
  obtain ⟨m, hm, he⟩ := h ()
  rw [Ideal.map_id, Fin.prod_univ_one] at he
  have hmax := (hm 0).1
  rw [← he] at hmax
  have hle : Ideal.span {(6 : ℤ)} ≤ Ideal.span {2} :=
    Ideal.span_singleton_le_span_singleton.2 (by norm_num)
  have hne : Ideal.span {(2 : ℤ)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top, Int.isUnit_iff]; norm_num
  have h2 : (2 : ℤ) ∈ Ideal.span {(6 : ℤ)} := by
    rw [hmax.eq_of_le hne hle]; exact Ideal.mem_span_singleton_self 2
  rw [Ideal.mem_span_singleton] at h2
  norm_num at h2

/-- Non-instance: `(0)` is not a Cartier divisor, even over an `S` with no geometric points.
Catalogue: nt-def-relative-cartier-divisor-of-degree-d. -/
theorem bot_not_isRelativeCartierDivisor :
    ¬ IsRelativeCartierDivisor 0 (Ax := fun _ : Empty => ℤ) (fun _ => RingHom.id ℤ)
      (⊥ : Ideal ℤ) := by
  rintro ⟨⟨ξ, hξ, he⟩, -⟩
  rw [eq_comm, Ideal.span_singleton_eq_bot] at he
  exact zero_notMem_nonZeroDivisors (he ▸ hξ)

/-- Degenerate case `d = 0`: the empty divisor `(1)` is a relative Cartier divisor of degree `0`.
Catalogue: nt-def-relative-cartier-divisor-of-degree-d. -/
theorem top_isRelativeCartierDivisor_zero :
    IsRelativeCartierDivisor 0 (Ax := fun _ : Unit => ℤ) (fun _ => RingHom.id ℤ) (⊤ : Ideal ℤ) :=
  ⟨⟨1, one_mem _, Ideal.span_singleton_one.symm⟩, fun _ => ⟨Fin.elim0, fun i => i.elim0, by
    simp [Ideal.one_eq_top]⟩⟩

/-- The kernel of the untilt `ℤ → ℤ/2` is `(2)`. -/
theorem ker_castZMod_two : RingHom.ker (Int.castRingHom (ZMod 2)) = Ideal.span {(2 : ℤ)} := by
  ext x
  simp only [RingHom.mem_ker, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat,
    Ideal.mem_span_singleton]

/-- Colliding untilts `θ₁ = θ₂ : ℤ → ℤ/2`: the ideal `ker θ₁ · ker θ₂ = (4)` of
`S₁^♯ + S₂^♯` is a relative Cartier divisor of degree `2`.
Catalogue: nt-def-relative-cartier-divisor-of-degree-d. -/
theorem ker_mul_ker_isRelativeCartierDivisor_two :
    IsRelativeCartierDivisor 2 (Ax := fun _ : Unit => ℤ) (fun _ => RingHom.id ℤ)
      (RingHom.ker (Int.castRingHom (ZMod 2)) * RingHom.ker (Int.castRingHom (ZMod 2))) := by
  rw [ker_castZMod_two, Ideal.span_singleton_mul_span_singleton]
  refine ⟨⟨2 * 2, mem_nonZeroDivisors_of_ne_zero (by norm_num), rfl⟩,
    fun _ => ⟨fun _ => Ideal.span {2}, fun _ => ⟨PrincipalIdealRing.isMaximal_of_irreducible
      Int.prime_two.irreducible, 2, mem_nonZeroDivisors_of_ne_zero (by norm_num), rfl⟩, ?_⟩⟩
  rw [Ideal.map_id, Fin.prod_univ_two, Ideal.span_singleton_mul_span_singleton]

/-- Non-instance: for the same colliding untilts the intersection
`ker (RingHom.pi θ) = ker θ₁ ∩ ker θ₂ = (2)` is not of degree `2`.
Catalogue: nt-def-relative-cartier-divisor-of-degree-d. -/
theorem ker_pi_not_isRelativeCartierDivisor_two :
    ¬ IsRelativeCartierDivisor 2 (Ax := fun _ : Unit => ℤ) (fun _ => RingHom.id ℤ)
      (RingHom.ker (RingHom.pi fun _ : Fin 2 => Int.castRingHom (ZMod 2))) := by
  have hk : RingHom.ker (RingHom.pi fun _ : Fin 2 => Int.castRingHom (ZMod 2)) =
      Ideal.span {(2 : ℤ)} := by
    rw [← ker_castZMod_two]
    ext x
    simp only [RingHom.mem_ker]
    exact ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  rw [hk]
  rintro ⟨-, h⟩
  obtain ⟨m, hm, he⟩ := h ()
  rw [Ideal.map_id, Fin.prod_univ_two] at he
  have h2max : (Ideal.span {(2 : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible
  have hne i : m i ≠ ⊤ := (hm i).1.ne_top
  have h0 : m 0 = Ideal.span {2} := (h2max.eq_of_le (hne 0) (he ▸ Ideal.mul_le_left)).symm
  have h1 : m 1 = Ideal.span {2} := (h2max.eq_of_le (hne 1) (he ▸ Ideal.mul_le_right)).symm
  rw [h0, h1, Ideal.span_singleton_mul_span_singleton] at he
  have : (2 : ℤ) ∈ Ideal.span {(2 * 2 : ℤ)} := he ▸ Ideal.mem_span_singleton_self 2
  rw [Ideal.mem_span_singleton] at this
  norm_num at this

/-- Test (`d = 1`): along `I = ker θ`, `B⁺_{Div¹}` is the library's `B_dR⁺`
(`PeriodSheaf.BdRPlus`).
Catalogue: nt-con-the-rings-b-div-d-s-and-b-div-d-s. -/
theorem bDivPlus_ker_eq_bdRPlus {A C : Type u} [CommRing A] [CommRing C] (θ : A →+* C) :
    BDivPlus (RingHom.ker θ) = BdRPlus θ :=
  rfl

/-- Test (`d = 1`): when `ξ` generates `ker θ`, `B_{Div¹}` is the library's `B_dR`
(`PeriodSheaf.BdR`).
Catalogue: nt-con-the-rings-b-div-d-s-and-b-div-d-s. -/
theorem bDiv_eq_bdR {A C : Type u} [CommRing A] [CommRing C] (θ : A →+* C) (ξ : A)
    (h : RingHom.ker θ = Ideal.span {ξ}) : BDiv ξ = BdR θ ξ := by
  unfold BDiv BdR BdRPlus
  rw [h]

/-- The completion along the unit ideal is the zero ring. -/
theorem subsingleton_bDivPlus {A : Type} [CommRing A] (I : Ideal A) (hI : I = ⊤) :
    Subsingleton (BDivPlus I) :=
  ⟨fun _ _ => AdicCompletion.ext_evalₐ fun n =>
    @Subsingleton.elim _ (Ideal.Quotient.subsingleton_iff.2 (by rw [hI, Ideal.top_pow])) _ _⟩

/-- Degenerate case `d = 0`: along the empty divisor `B⁺ = 0`.
Catalogue: nt-con-the-rings-b-div-d-s-and-b-div-d-s. -/
theorem bDivPlus_top_subsingleton : Subsingleton (BDivPlus (⊤ : Ideal ℤ)) :=
  subsingleton_bDivPlus ⊤ rfl

/-- `ξ = 2` is not a unit of `B⁺ = ℤ₂` (the completion does not invert the divisor).
Catalogue: nt-con-the-rings-b-div-d-s-and-b-div-d-s. -/
theorem bDivPlus_two_not_isUnit : ¬ IsUnit (2 : B₂) := by
  intro h
  have h1 := h.map (AdicCompletion.evalₐ I₂ 1)
  rw [map_ofNat] at h1
  have : Nontrivial (ℤ ⧸ I₂ ^ 1) := Ideal.Quotient.nontrivial_iff.2 (by
    rw [pow_one, Ne, Ideal.span_singleton_eq_top, Int.isUnit_iff]; norm_num)
  have h2 : (2 : ℤ ⧸ I₂ ^ 1) = 0 := by
    rw [← map_ofNat (Ideal.Quotient.mk (I₂ ^ 1)) 2, Ideal.Quotient.eq_zero_iff_mem, pow_one]
    exact Ideal.mem_span_singleton_self 2
  rw [h2] at h1
  exact not_isUnit_zero h1

/-- The image of `ξ = 2` in `B = B⁺[1/ξ]` is a unit.
Catalogue: nt-con-completion-b-along-a-degree-d-divisor-and-its-localization-b. -/
theorem bDiv_two_isUnit : IsUnit (algebraMap B₂ (BDiv (2 : ℤ)) (algebraMap ℤ B₂ 2)) :=
  IsLocalization.Away.algebraMap_isUnit _

/-- `B = B⁺[1/ξ]` is not the zero ring along the divisor `(2)` over `ℤ` (`B = ℚ₂`): no power of
`ξ = 2` vanishes in `B⁺ = ℤ₂`.
Catalogue: nt-con-completion-b-along-a-degree-d-divisor-and-its-localization-b. -/
theorem bDiv_two_nontrivial : Nontrivial (BDiv (2 : ℤ)) := by
  rw [← not_subsingleton_iff_nontrivial,
    IsLocalization.subsingleton_iff (M := Submonoid.powers (algebraMap ℤ B₂ 2))]
  rintro ⟨n, hn⟩
  rw [map_ofNat] at hn
  have h1 := congrArg (AdicCompletion.evalₐ I₂ (n + 1)) hn
  rw [map_pow, map_ofNat, map_zero, ← map_ofNat (Ideal.Quotient.mk (I₂ ^ (n + 1))) 2, ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1
  have h2 := Int.le_of_dvd (by positivity) h1
  rw [pow_succ] at h2
  linarith [pow_pos (two_pos : (0 : ℤ) < 2) n]

/-- Degenerate case `d = 0`: along the empty divisor `(1)`, `B = 0`.
Catalogue: nt-con-completion-b-along-a-degree-d-divisor-and-its-localization-b. -/
theorem bDiv_one_subsingleton : Subsingleton (BDiv (1 : ℤ)) := by
  have := subsingleton_bDivPlus (Ideal.span {(1 : ℤ)}) Ideal.span_singleton_one
  have h : (0 : BDivPlus (Ideal.span {(1 : ℤ)})) = 1 := Subsingleton.elim _ _
  have h1 := congrArg (algebraMap (BDivPlus (Ideal.span {(1 : ℤ)})) (BDiv (1 : ℤ))) h
  exact subsingleton_of_zero_eq_one (((map_zero _).symm.trans h1).trans (map_one _))

/-- Degenerate case: over the empty divisor `L⁺Z(S) = Z(0)` is a point, even for `Z = Spec ℤ[1/2]`
which has no `ℤ`-points.
Catalogue: nt-def-positive-loop-space-loop-space-beilinson-drinfeld-version. -/
theorem positiveLoopSpace_top_nonempty :
    Nonempty (positiveLoopSpace ℤ (Localization.Away (2 : ℤ)) (⊤ : Ideal ℤ)) := by
  have := subsingleton_bDivPlus (⊤ : Ideal ℤ) rfl
  exact ⟨IsLocalization.Away.liftAlgHom (2 : ℤ) (S := Localization.Away (2 : ℤ))
    (f := Algebra.ofId ℤ (BDivPlus (⊤ : Ideal ℤ))) (isUnit_of_subsingleton _)⟩

/-- `L⁺Z(S) = ∅` for `Z = Spec ℤ[1/2]` along `(2)`: `2` is not a unit of `B⁺`.
Catalogue: nt-def-positive-loop-space-loop-space-beilinson-drinfeld-version. -/
theorem positiveLoopSpace_two_isEmpty :
    IsEmpty (positiveLoopSpace ℤ (Localization.Away (2 : ℤ)) I₂) := by
  refine ⟨fun φ => bDivPlus_two_not_isUnit ?_⟩
  have h := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (2 : ℤ)) (2 : ℤ)).map φ
  rwa [AlgHom.commutes, map_ofNat] at h

/-- `LZ(S) ≠ ∅` for `Z = Spec ℤ[1/2]` along `(2)`: `2` is a unit of `B`.
Catalogue: nt-def-positive-loop-space-loop-space-beilinson-drinfeld-version. -/
theorem loopSpace_two_nonempty : Nonempty (loopSpace ℤ (Localization.Away (2 : ℤ)) (2 : ℤ)) :=
  ⟨IsLocalization.Away.liftAlgHom (2 : ℤ) (S := Localization.Away (2 : ℤ))
    (f := Algebra.ofId ℤ (BDiv (2 : ℤ))) (by
      show IsUnit ((Algebra.ofId ℤ (BDiv (2 : ℤ))).toRingHom 2)
      rw [RingHom.ext_int (Algebra.ofId ℤ (BDiv (2 : ℤ))).toRingHom
        ((algebraMap B₂ (BDiv (2 : ℤ))).comp (algebraMap ℤ B₂))]
      exact bDiv_two_isUnit)⟩

/-- `H →ₐ[k] B ≃ (of k H ⟶ of k B)` in `CommAlgCat k`. -/
def algHomEquivHom (k : Type u) [CommRing k] (H B : Type u) [CommRing H] [Algebra k H]
    [CommRing B] [Algebra k B] : (H →ₐ[k] B) ≃ (CommAlgCat.of k H ⟶ CommAlgCat.of k B) where
  toFun f := CommAlgCat.ofHom f
  invFun g := g.hom
  left_inv _ := rfl
  right_inv _ := rfl

/-- Test (`d = 1`, `Z = G`): for `G` represented by `H` over a field `k`,
`L⁺_{Div¹} Z(S) = Z(B_dR⁺)` is the library's positive loop group `L⁺G(S) = G(B_dR⁺)`.
Catalogue: nt-def-positive-loop-space-loop-space-beilinson-drinfeld-version. -/
theorem positiveLoopSpace_ker_equiv {k : Type u} [Field k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    (H : Type u) [CommRing H] [Algebra k H]
    (e : G ⋙ forget GrpCat ≅ coyoneda.obj (op (CommAlgCat.of k H)))
    {A C : Type u} [CommRing A] [CommRing C] [Algebra k A] (θ : A →+* C) :
    Nonempty (positiveLoopSpace k H (RingHom.ker θ) ≃ AlgebraicGroup.positiveLoopGroup G θ) :=
  ⟨(algHomEquivHom k H _).trans (e.app (CommAlgCat.of k (BdRPlus θ))).toEquiv.symm⟩

/-- Test (`d = 1`, `Z = G`): for `G` represented by `H` over a field `k` and `ker θ = (ξ)`,
`L_{Div¹} Z(S) = Z(B_dR)` is the library's loop group `LG(S) = G(B_dR)`.
Catalogue: nt-def-positive-loop-space-loop-space-beilinson-drinfeld-version. -/
theorem loopSpace_equiv {k : Type u} [Field k] (G : CommAlgCat.{u} k ⥤ GrpCat.{u})
    (H : Type u) [CommRing H] [Algebra k H]
    (e : G ⋙ forget GrpCat ≅ coyoneda.obj (op (CommAlgCat.of k H)))
    {A C : Type u} [CommRing A] [CommRing C] [Algebra k A] (θ : A →+* C) (ξ : A)
    (h : RingHom.ker θ = Ideal.span {ξ}) :
    Nonempty (loopSpace k H ξ ≃ AlgebraicGroup.loopGroup G θ ξ) := by
  refine ⟨(algHomEquivHom k H _).trans ((e.app (CommAlgCat.of k (BDiv ξ))).toEquiv.symm.trans ?_)⟩
  unfold AlgebraicGroup.loopGroup BdR BdRPlus BDiv
  rw [h]
  exact Equiv.refl _

/-- Affine characterisation: for `Z = Spec H` over `O`, `T_Z(S)` is `Z(A/I) = (H →ₐ[O] A/I)`,
the `O(D_S)`-points of `Z`.
Catalogue: nt-con-the-sheaf-t-z-of-maps-from-the-cartier-divisor-to-a-scheme-z. -/
theorem divisorMaps_spec_equiv (O : Type u) [CommRing O] {A : Type u} [CommRing A] [Algebra O A]
    (I : Ideal A) (H : Type u) [CommRing H] [Algebra O H] :
    Nonempty (divisorMaps O I (Spec (CommRingCat.of H))
        (Spec.map (CommRingCat.ofHom (algebraMap O H))) ≃ (H →ₐ[O] A ⧸ I)) := by
  refine ⟨(Equiv.subtypeEquiv (p := fun g => g ≫ _ = _)
    (q := fun φ => CommRingCat.ofHom (algebraMap O H) ≫ φ =
      CommRingCat.ofHom (algebraMap O (A ⧸ I))) Spec.homEquiv fun g => ?_).trans
    { toFun φ := { φ.1.hom with commutes' r := congrArg (fun f => f.hom r) φ.2 }
      invFun f := ⟨CommRingCat.ofHom f.toRingHom, by ext r; exact f.commutes r⟩
      left_inv _ := rfl
      right_inv _ := rfl }⟩
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  rw [Spec.homEquiv_apply, Spec.preimage_map, ← Spec.map_comp, Spec.map_inj]

/-- Degenerate case `d = 0`: `D_S = ∅` maps uniquely to any `Z`, even the empty scheme.
Catalogue: nt-con-the-sheaf-t-z-of-maps-from-the-cartier-divisor-to-a-scheme-z. -/
theorem divisorMaps_top_nonempty :
    Nonempty (divisorMaps ℤ (⊤ : Ideal ℤ) ∅ (Scheme.emptyTo _)) := by
  have : Subsingleton (ℤ ⧸ (⊤ : Ideal ℤ)) := Ideal.Quotient.subsingleton_iff.2 rfl
  have : IsEmpty (Spec (CommRingCat.of (ℤ ⧸ (⊤ : Ideal ℤ)))) :=
    inferInstanceAs (IsEmpty (PrimeSpectrum (ℤ ⧸ (⊤ : Ideal ℤ))))
  exact ⟨⟨isInitialOfIsEmpty.to _, isInitialOfIsEmpty.hom_ext _ _⟩⟩

/-- Non-instance: the nonempty divisor `(2)` has no map to the empty scheme.
Catalogue: nt-con-the-sheaf-t-z-of-maps-from-the-cartier-divisor-to-a-scheme-z. -/
theorem divisorMaps_two_isEmpty : IsEmpty (divisorMaps ℤ I₂ ∅ (Scheme.emptyTo _)) := by
  have : Nontrivial (ℤ ⧸ I₂) := Ideal.Quotient.nontrivial_iff.2 (by
    rw [Ne, Ideal.span_singleton_eq_top, Int.isUnit_iff]; norm_num)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (ℤ ⧸ I₂)
  exact ⟨fun g => IsEmpty.elim (inferInstance : IsEmpty (∅ : Scheme))
    (g.1.base (⟨M, hM.isPrime⟩ : PrimeSpectrum (ℤ ⧸ I₂)))⟩

/-- Degenerate case: over the empty divisor `L⁺𝔾_m(S) = 𝔾_m(0)` is trivial.
Catalogue: nt-con-loop-group-positive-loop-group-2. -/
theorem positiveLoopGroupDiv_top_subsingleton :
    Subsingleton (AlgebraicGroup.positiveLoopGroupDiv 𝔾ₘℤ (⊤ : Ideal ℤ)) := by
  have := subsingleton_bDivPlus (⊤ : Ideal ℤ) rfl
  change Subsingleton (BDivPlus (⊤ : Ideal ℤ))ˣ
  infer_instance

/-- The equation `ξ = 2` of the divisor (its image in `B`) is a point of `L𝔾_m(S)`.
Catalogue: nt-con-loop-group-positive-loop-group-2. -/
theorem loopGroupDiv_two : ∃ u : AlgebraicGroup.loopGroupDiv 𝔾ₘℤ (2 : ℤ),
    ((show (BDiv (2 : ℤ))ˣ from u) : BDiv (2 : ℤ)) = algebraMap B₂ _ (algebraMap ℤ B₂ 2) :=
  ⟨bDiv_two_isUnit.unit, rfl⟩

/-- Non-instance: `ξ = 2` is not a point of `L⁺𝔾_m(S)`.
Catalogue: nt-con-loop-group-positive-loop-group-2. -/
theorem positiveLoopGroupDiv_two :
    ¬ ∃ u : AlgebraicGroup.positiveLoopGroupDiv 𝔾ₘℤ I₂, ((show B₂ˣ from u) : B₂) = 2 := by
  rintro ⟨u, hu⟩
  apply bDivPlus_two_not_isUnit
  rw [← hu]
  exact Units.isUnit _

/-- `-1 ∈ 𝔾_m(ℤ₂) = L⁺𝔾_m(S)`. -/
def negOne : (𝔾ₘℤ).obj (CommAlgCat.of ℤ B₂) := (-1 : B₂ˣ)

/-- Degenerate case `m = 0`: `(L⁺𝔾_m)_{≥0}` is all of `L⁺𝔾_m`.
Catalogue: nt-con-principal-congruence-subgroups. -/
theorem principalCongruenceSubgroupDiv_zero :
    AlgebraicGroup.principalCongruenceSubgroupDiv 𝔾ₘℤ I₂ 0 = ⊤ := by
  refine eq_top_iff.2 fun g _ => ?_
  have hs : Subsingleton (B₂ ⧸ J₂ ^ 0) :=
    Ideal.Quotient.subsingleton_iff.2 (by rw [pow_zero, Ideal.one_eq_top])
  exact MonoidHom.mem_ker.2 (Units.ext (@Subsingleton.elim (B₂ ⧸ J₂ ^ 0) hs _ _))

/-- `-1 ≡ 1 mod 2`, so `-1 ∈ (L⁺𝔾_m)_{≥1}`.
Catalogue: nt-con-principal-congruence-subgroups. -/
theorem negOne_mem_one : negOne ∈ AlgebraicGroup.principalCongruenceSubgroupDiv 𝔾ₘℤ I₂ 1 := by
  refine MonoidHom.mem_ker.2 (Units.ext ?_)
  change Ideal.Quotient.mk (J₂ ^ 1) (-1 : B₂) = 1
  rw [← map_one (Ideal.Quotient.mk (J₂ ^ 1)), Ideal.Quotient.eq, pow_one]
  have h : (-1 - 1 : B₂) = algebraMap ℤ B₂ (-2) := by
    rw [map_neg, map_ofNat]; norm_num
  rw [h]
  exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton.2 ⟨-1, by norm_num⟩)

/-- `-1 ≢ 1 mod 4`, so `-1 ∉ (L⁺𝔾_m)_{≥2}`: the filtration is by `Iᵐ`, not `I`.
Catalogue: nt-con-principal-congruence-subgroups. -/
theorem negOne_not_mem_two :
    negOne ∉ AlgebraicGroup.principalCongruenceSubgroupDiv 𝔾ₘℤ I₂ 2 := by
  intro h
  have h0 := MonoidHom.mem_ker.1 h
  have h1 : Ideal.Quotient.mk (J₂ ^ 2) (-1 : B₂) = Ideal.Quotient.mk (J₂ ^ 2) 1 := by
    rw [map_one]; exact congrArg Units.val h0
  rw [Ideal.Quotient.eq] at h1
  have h2 := Ideal.mem_map_of_mem (AdicCompletion.evalₐ I₂ 2).toRingHom h1
  rw [Ideal.map_pow, Ideal.map_map, RingHom.ext_int ((AdicCompletion.evalₐ I₂ 2).toRingHom.comp
    (algebraMap ℤ B₂)) (Ideal.Quotient.mk (I₂ ^ 2)), ← Ideal.map_pow, Ideal.map_quotient_self,
    Ideal.mem_bot, map_sub, map_neg, map_one, ← map_one (Ideal.Quotient.mk (I₂ ^ 2)), ← map_neg,
    ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at h2
  norm_num at h2

end FarguesFontaine.DivisorSanity
