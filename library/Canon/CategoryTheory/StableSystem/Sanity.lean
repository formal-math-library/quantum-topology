import Canon.CategoryTheory.StableSystem
import Canon.Lemmas.CategoryTheory.StableSystem.Matrices
import Canon.Lemmas.CategoryTheory.StableSystem.PseudoColimit
import Canon.Lemmas.CategoryTheory.StableSystem.Thickenings
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.RingTheory.Ideal.Span

/-!
# Tests of the colimit of a sequence of categories

The category of stable systems is the pseudocolimit of the sequence.  Each object of a level is a
member of a system, each map of members at one level is a member of a compatible family, and systems
are isomorphic when late members are.  Along identity functors the maps between constant systems are
the maps, and along zero functors every system is zero.  For a sequence of rings the systems of
finite free modules are those over the colimit of the rings.  For an ideal `I` of a commutative ring
`A` the systems of modules over the rings `A ⧸ I ^ n` are the `A`-modules killed by a power of `I`.
-/

noncomputable section

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.StableSystemTests

variable (R : Type w) [CommRing R] {D : Type u} [Category.{v} D] [Preadditive D] [Linear R D]

/-- The constant system along identity functors. -/
def constant (X : D) : StableSystemCat R (C := fun _ => D) (fun _ => 𝟭 D) :=
  ⟨fun _ => X, 0, fun _ _ => Iso.refl X⟩

/-- The germ of a constant family. -/
def constantMap {X Y : D} (f : X ⟶ Y) : constant R X ⟶ constant R Y :=
  StableSystem.Hom.mk ⟨fun _ => f, ⟨0, fun _ _ _ _ => by simp [constant]⟩⟩

/-- Value. Along identity functors the maps between constant systems are the maps. -/
theorem bijective_constantMap (X Y : D) :
    Function.Bijective (constantMap R (X := X) (Y := Y)) := by
  refine ⟨fun f g h => ?_, fun g => ?_⟩
  · obtain ⟨m, hm⟩ := StableSystem.Hom.mk_eq_mk.1 h
    exact hm m le_rfl
  · obtain ⟨g, rfl⟩ := StableSystem.Hom.mk_surjective g
    obtain ⟨m, hm⟩ := g.2
    refine ⟨g.1 m, StableSystem.Hom.mk_eq_mk.2 ⟨m, fun n hn => ?_⟩⟩
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have := hm n hn (Nat.zero_le _) (Nat.zero_le _)
      simp only [constant, Functor.id_map, Functor.id_obj, Iso.refl_hom, Category.comp_id,
        Category.id_comp] at this
      exact ih.trans this

/-- Value. This bijection is linear. -/
theorem isLinearMap_constantMap (X Y : D) : IsLinearMap R (constantMap R (X := X) (Y := Y)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

variable {C : ℕ → Type u} [∀ n, Category.{v} (C n)] [∀ n, Preadditive (C n)]
  [∀ n, Linear R (C n)] (F : ∀ n, C n ⥤ C (n + 1)) [∀ n, (F n).Additive] [∀ n, (F n).Linear R]

/-- Property. Maps of systems are added and multiplied by scalars member by member. -/
theorem isLinearMap_mk (A B : StableSystemCat R F) :
    IsLinearMap R (fun f : StableSystem.compatibleFamilies R A B =>
      (StableSystem.Hom.mk f : A ⟶ B)) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Property. A system may be started later. -/
theorem nonempty_iso_later (A : StableSystemCat R F) (m : ℕ) (hm : StableSystem.start A ≤ m) :
    Nonempty (A ≅
      (⟨StableSystem.obj A, m, fun n hn => StableSystem.iso A n (hm.trans hn)⟩ :
        StableSystemCat R F)) := by
  refine ⟨⟨StableSystem.Hom.mk ⟨fun n => 𝟙 _, ⟨0, fun n _ hA hB => by simp⟩⟩,
    StableSystem.Hom.mk ⟨fun n => 𝟙 _, ⟨0, fun n _ hA hB => by simp⟩⟩, ?_, ?_⟩⟩
  · exact StableSystem.Hom.mk_eq_mk.2 ⟨0, fun n _ => Category.id_comp _⟩
  · exact StableSystem.Hom.mk_eq_mk.2 ⟨0, fun n _ => Category.id_comp _⟩

/-- Property. A system whose members vanish from some index on is zero. -/
theorem isZero_of_eventually (A : StableSystemCat R F) (m : ℕ)
    (h : ∀ n, m ≤ n → Limits.IsZero (StableSystem.obj A n)) : Limits.IsZero A := by
  refine ⟨fun B => ⟨⟨⟨0⟩, fun g => ?_⟩⟩, fun B => ⟨⟨⟨0⟩, fun g => ?_⟩⟩⟩
  · obtain ⟨g, rfl⟩ := StableSystem.Hom.mk_surjective g
    exact StableSystem.Hom.mk_eq_mk.2 ⟨m, fun n hn => (h n hn).eq_of_src _ _⟩
  · obtain ⟨g, rfl⟩ := StableSystem.Hom.mk_surjective g
    exact StableSystem.Hom.mk_eq_mk.2 ⟨m, fun n hn => (h n hn).eq_of_tgt _ _⟩

/-- Value. Along zero functors every system is zero. -/
theorem isZero_of_zero_functors (hF : ∀ n X, Limits.IsZero ((F n).obj X))
    (A : StableSystemCat R F) : Limits.IsZero A := by
  refine isZero_of_eventually R F A (StableSystem.start A + 1) fun n hn => ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact (hF n _).of_iso (StableSystem.iso A n (Nat.succ_le_succ_iff.1 hn)).symm

/-- Example. There are systems with a non-zero map. -/
theorem exists_map_ne_zero :
    constantMap ℚ (𝟙 (ModuleCat.of ℚ ℚ)) ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := StableSystem.Hom.mk_eq_mk.1
    (h : StableSystem.Hom.mk _ = StableSystem.Hom.mk 0)
  have h1 := hm m le_rfl
  have := ModuleCat.hom_ext_iff.1 h1
  have h2 : (1 : ℚ) = 0 := LinearMap.congr_fun this (1 : ℚ)
  exact one_ne_zero h2

/-- Property. Every object of a level is a member of a system that is stable from this level on. -/
theorem exists_member [∀ n, Nonempty (C n)] {n : ℕ} (X : C n) :
    ∃ A : StableSystem F, A.start ≤ n ∧ Nonempty (A.obj n ≅ X) :=
  ⟨_, StableSystemCat.start_spreadSystem_le ℤ F n X, ⟨StableSystemCat.spreadSystemIso ℤ F n X⟩⟩

/-- Property. For two systems, each map of their members at a level where both are stable is a member
of a compatible family. -/
theorem exists_family {A B : StableSystem F} {n : ℕ} (hA : A.start ≤ n) (hB : B.start ≤ n)
    (g : A.obj n ⟶ B.obj n) : ∃ f ∈ StableSystem.compatibleFamilies R A B, f n = g :=
  let ⟨f, hf, hc⟩ := StableSystem.exists_compatibleFrom hA hB g
  ⟨f, ⟨n, hc⟩, hf⟩

/-- Property. Two systems are isomorphic if and only if their members at some late level are. -/
theorem nonempty_iso_iff (A B : StableSystemCat R F) :
    Nonempty (A ≅ B) ↔ ∃ n, StableSystem.start A ≤ n ∧ StableSystem.start B ≤ n ∧
      Nonempty (StableSystem.obj A n ≅ StableSystem.obj B n) := by
  refine ⟨fun ⟨e⟩ => ?_, fun ⟨n, hA, hB, ⟨e⟩⟩ => StableSystemCat.nonempty_iso_of_iso hA hB e⟩
  obtain ⟨f, hf⟩ := StableSystem.Hom.mk_surjective e.hom
  obtain ⟨g, hg⟩ := StableSystem.Hom.mk_surjective e.inv
  obtain ⟨m, hm⟩ := StableSystem.Hom.mk_eq_mk.1
    ((congrArg₂ StableSystem.Hom.comp hf hg).trans e.hom_inv_id)
  obtain ⟨m', hm'⟩ := StableSystem.Hom.mk_eq_mk.1
    ((congrArg₂ StableSystem.Hom.comp hg hf).trans e.inv_hom_id)
  exact ⟨m + m' + StableSystem.start A + StableSystem.start B, by omega, by omega,
    ⟨⟨f.1 _, g.1 _, hm _ (by omega), hm' _ (by omega)⟩⟩⟩

/-- Property. For a diagram of linear categories over the natural numbers, the category of stable
systems is the pseudocolimit. -/
theorem nonempty_equivalence_pseudoColimit (F : LocallyDiscrete ℕ ⥤ᵖ Cat.{v, u})
    [∀ n : ℕ, Nonempty (F.obj ⟨n⟩)] [∀ n : ℕ, Preadditive (F.obj ⟨n⟩)]
    [∀ n : ℕ, Linear R (F.obj ⟨n⟩)]
    [∀ n : ℕ, (F.map (homOfLE n.le_succ).toLoc).toFunctor.Additive]
    [∀ n : ℕ, (F.map (homOfLE n.le_succ).toLoc).toFunctor.Linear R] :
    Nonempty (StableSystemCat R (C := fun n => F.obj ⟨n⟩)
      (fun n => (F.map (homOfLE n.le_succ).toLoc).toFunctor) ≌ Published2.PseudoColimit F) :=
  have := StableSystemCat.isEquivalence_toPseudoColimit (F := F) (R := R)
  ⟨(StableSystemCat.toPseudoColimit F R).asEquivalence⟩

/-- Example. A module over a commutative ring `A` that is killed by `I ^ m` is a module over each
ring `A ⧸ I ^ n` with `m ≤ n`, and these are a system along the restriction of scalars. -/
theorem exists_killed_system {A : Type u} [CommRing A] (I : Ideal A) (M : ModuleCat.{v} A) {m : ℕ}
    (hM : I ^ m ≤ Module.annihilator A M) :
    ∃ X : StableSystem (C := fun n => ModuleCat.{v} (A ⧸ I ^ n))
      (fun n => ModuleCat.restrictScalars (Ideal.Quotient.factorPow I n.le_succ)),
      X.start = m ∧ ∀ n, m ≤ n →
        Nonempty ((ModuleCat.restrictScalars (Ideal.Quotient.mk (I ^ n))).obj (X.obj n) ≅ M) :=
  StableSystemCat.exists_killed_system I M hM

/-- Example. For an ideal `I` of a commutative ring `A`, the modules over `A ⧸ I ^ n`, restricted to
`A ⧸ I ^ (n + 1)`, are the quasi-coherent modules on an increasing union of closed subschemes. Their
colimit is the category of the `A`-modules that are killed by a power of `I`. -/
theorem nonempty_equivalence_killedByPower {A : Type u} [CommRing A] (I : Ideal A) :
    Nonempty (StableSystemCat ℤ (C := fun n => ModuleCat.{v} (A ⧸ I ^ n))
        (fun n => ModuleCat.restrictScalars (Ideal.Quotient.factorPow I n.le_succ)) ≌
      ObjectProperty.FullSubcategory fun M : ModuleCat.{v} A =>
        ∃ n, I ^ n ≤ Module.annihilator A M) :=
  StableSystemCat.nonempty_equivalence_killedByPower I

/-- Example. For a sequence `A` of commutative rings the colimit of the categories of finite free
modules over the rings, along the extension of scalars, is the category of finite free modules over
the colimit of the rings. The maps of finite free modules are matrices. -/
theorem nonempty_equivalence_mat (A : ℕ ⥤ CommRingCat.{0}) {c : Limits.Cocone A}
    (hc : Limits.IsColimit c) : Nonempty (StableSystemCat ℤ (C := fun n => Mat (A.obj n))
      (fun n => StableSystemCat.extendMat (A.map (homOfLE n.le_succ)).hom) ≌ Mat c.pt) :=
  have := StableSystemCat.isEquivalence_lift_matColimitIso hc
  ⟨(StableSystemCat.lift (StableSystemCat.matColimitIso c)).asEquivalence⟩

/-- Non-example. The modules `ℤ ⧸ 2 ^ n` over the rings `ℤ ⧸ 2 ^ n` are not the members of a system:
restricted to the next ring, none of them is the next one. -/
theorem not_exists_unit : ¬ ∃ X : StableSystem
    (C := fun n => ModuleCat.{0} (ℤ ⧸ Ideal.span {(2 : ℤ)} ^ n))
    (fun n => ModuleCat.restrictScalars (Ideal.Quotient.factorPow _ n.le_succ)),
      ∀ n, Nonempty (X.obj n ≅ ModuleCat.of _ (ℤ ⧸ Ideal.span {(2 : ℤ)} ^ n)) := by
  rintro ⟨X, hX⟩
  let n := X.start
  obtain ⟨e⟩ := hX (n + 1)
  let e' := X.iso n le_rfl ≪≫ e
  let r : ℤ ⧸ Ideal.span {(2 : ℤ)} ^ (n + 1) := Ideal.Quotient.mk _ (2 ^ n)
  have hr : Ideal.Quotient.factorPow (Ideal.span {(2 : ℤ)}) n.le_succ r = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self 2) n)
  have h : r • e'.inv 1 = 0 := (congrArg (fun s => s • (show X.obj n from e'.inv 1)) hr).trans
    (zero_smul _ _)
  have h0 : r = 0 := by
    have h := (e'.hom.hom.map_smul r (e'.inv 1)).symm.trans
      ((congrArg e'.hom h).trans (map_zero e'.hom.hom))
    rw [← ModuleCat.comp_apply, e'.inv_hom_id] at h
    simpa using h
  have h1 := Ideal.Quotient.eq_zero_iff_mem.1 h0
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h1
  exact absurd ((pow_dvd_pow_iff two_ne_zero (by simp [Int.isUnit_iff])).1 h1) (by omega)

end CategoryTheory.StableSystemTests

end
